/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslProofs
public import LeanQbe.T.Examples.Crypto.AesGcm.Proofs
public import LeanQbe.T.Examples.Crypto.CtKit
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# BoringSSL-Fidelity In-Place-Safe AES-GCM Constant-Time Proofs (`AesGcm.BoringSslCtProofs`)

Formally verifies dynamic DOIT constant-time noninterference over `ObsSem.ct` (`<= std3`, `0` ISA
imports) for all `29` functions in `aesGcmBsslMod`:
1. Exact microarchitectural `LeakTrace` descriptors for `$gcm_check_alias`, `$gcm_ct_eq_n`,
   `$gcm_copy_bytes`, `$aes{128,256}_gcm_bssl_seal`, `$aes{128,256}_gcm_bssl_open`, and
   `$aes{128,256}_gcm_bssl_open_inplace_entry` (disjoint and exact in-place!).
2. Extended `29`-function `aesGcmBsslCtEnv : WpEnvG LeakTrace` refining `aesGcmCtEnv`.
3. SmoothCT `Func.IsCT` & 2-run `Func.ct_noninterference` for `$gcm_check_alias` and
   `$gcm_ct_eq_n`, plus in-place `gcmGctrCore_inplace_ct`.
4. Stack-parametric `ObsSem.ct` proofs for `$aes{128,256}_gcm_bssl_{seal,open}` (disjoint &
   in-place) and `$aes{128,256}_gcm_bssl_open_inplace_entry`, closing
   `aesGcmBsslMod_ct_ok : ModuleOkG ObsSem.ct aesGcmBsslCtEnv aesGcmBsslMod`.
-/

set_option autoImplicit false
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Crypto.AesGcm

open Std.ExtHashMap LeanQbe.Bedrock2.Test
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.SemExt LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Crypto.CtKit
open scoped LeanQbe.T.FC

/-! ## 1. Exact Microarchitectural `LeakTrace` Descriptors & `aesGcmBsslCtEnv` -/

/-- Exact CT leakage trace of `$gcm_check_alias`: branchless (`0` branches, `0` mem accesses). -/
@[expose] public def gcmCheckAliasLeak : LeakTrace := []

/-- Exact CT leakage trace of `$gcm_ct_eq_n(pa, pb, n)`: independent of tag bytes! -/
@[expose] public def gcmCtEqNLeak (pa pb : BitVec 64) (n : Nat) : LeakTrace :=
  [.branch (decide (n = 0))] ++
    if n = 0 then []
    else doWhileLeak 0 n fun k =>
      [.load i8 (pa + BitVec.ofNat 64 k), .load i8 (pb + BitVec.ofNat 64 k)]

/-- Exact CT leakage trace of `$gcm_copy_bytes(dst, src, len)`. -/
@[expose] public def gcmCopyBytesLeak (dst src : BitVec 64) (len : Nat) : LeakTrace :=
  [.branch (decide (len = 0))] ++
    if len = 0 then []
    else doWhileLeak 0 len fun k =>
      [.load i8 (src + BitVec.ofNat 64 k), .store i8 (dst + BitVec.ofNat 64 k)]

/-- Exact stack-parametric CT leakage trace of valid `$aes{128,256}_gcm_bssl_seal` (both disjoint
and exact in-place `out = pt`), parameterized by stack workspace address `ws`. -/
@[expose] public def aesGcmBsslSealValidLeak (is256 : Bool)
    (out cfg aad : BitVec 64) (aadLen : Nat) (pt : BitVec 64) (ptLen tagLen : Nat)
    (ws : BitVec 64) : LeakTrace :=
  let nlOff : BitVec 64 := if is256 then 44#64 else 28#64
  let tlOff : BitVec 64 := if is256 then 52#64 else 36#64
  let moOff : BitVec 64 := if is256 then 60#64 else 44#64
  let ivOff : BitVec 64 := if is256 then 32#64 else 16#64
  let rkN : Nat := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
  let midN : Nat := if is256 then 13 else 9
  let workBytes : Nat := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
  let rk_buf := ws + 16#64
  let iv12 := cfg + ivOff
  let j0_ws := rk_buf + BitVec.ofNat 64 rkN
  let tag_ws := j0_ws + 144#64
  let tag_out := out + BitVec.ofNat 64 ptLen
  [.load i64 (cfg + nlOff), .load i64 (cfg + tlOff), .load i64 (cfg + moOff),
   .call "gcm_check_alias",
   .branch false, .branch false, .branch false, .branch false,
   .branch false, .branch false, .branch false] ++
  (if is256 then [.call "aes256_expand_key"] ++ aes256ExpandKeyLeak rk_buf cfg
   else [.call "aes128_expand_key"] ++ aes128ExpandKeyLeak rk_buf cfg) ++
  gcmInitWsLeak iv12 rk_buf j0_ws tag_ws midN ++
  [.call "gcm_gctr_core"] ++ gcmGctrCoreLeak out pt ptLen rk_buf j0_ws midN ++
  [.call "gcm_tag_core"] ++ gcmTagCoreLeak ws tag_ws aad aadLen out ptLen ++
  [.call "gcm_copy_bytes"] ++ gcmCopyBytesLeak tag_out ws tagLen ++
  [.call "gcm_memzero"] ++ gcmMemzeroLeak ws workBytes

/-- Exact stack-parametric CT leakage trace of valid `$aes{128,256}_gcm_bssl_open` (both disjoint
and exact in-place `out = ct_tag`): 100% independent of secret key, IV, AAD/CT bytes, and tag
verification outcome! -/
@[expose] public def aesGcmBsslOpenValidLeak (is256 : Bool)
    (out cfg aad : BitVec 64) (aadLen : Nat) (ct_tag : BitVec 64)
    (ctLen tagLen maxOutLen : Nat) (ws : BitVec 64) : LeakTrace :=
  let nlOff : BitVec 64 := if is256 then 44#64 else 28#64
  let tlOff : BitVec 64 := if is256 then 52#64 else 36#64
  let moOff : BitVec 64 := if is256 then 60#64 else 44#64
  let ivOff : BitVec 64 := if is256 then 32#64 else 16#64
  let rkN : Nat := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
  let midN : Nat := if is256 then 13 else 9
  let workBytes : Nat := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
  let tag_in := ct_tag + BitVec.ofNat 64 ctLen
  let rk_buf := ws + 16#64
  let iv12 := cfg + ivOff
  let j0_ws := rk_buf + BitVec.ofNat 64 rkN
  let tag_ws := j0_ws + 144#64
  [.load i64 (cfg + nlOff), .load i64 (cfg + tlOff), .load i64 (cfg + moOff),
   .call "gcm_check_alias",
   .branch false, .branch false, .branch false, .branch false,
   .branch false, .branch false, .branch false, .branch false] ++
  (if is256 then [.call "aes256_expand_key"] ++ aes256ExpandKeyLeak rk_buf cfg
   else [.call "aes128_expand_key"] ++ aes128ExpandKeyLeak rk_buf cfg) ++
  gcmInitWsLeak iv12 rk_buf j0_ws tag_ws midN ++
  [.call "gcm_tag_core"] ++ gcmTagCoreLeak ws tag_ws aad aadLen ct_tag ctLen ++
  [.call "gcm_ct_eq_n"] ++ gcmCtEqNLeak tag_in ws tagLen ++
  [.call "gcm_gctr_core"] ++ gcmGctrCoreLeak out ct_tag ctLen rk_buf j0_ws midN ++
  [.call "gcm_ct_mask_bytes"] ++ gcmCtMaskBytesLeak out maxOutLen ++
  [.call "gcm_memzero"] ++ gcmMemzeroLeak ws workBytes

/-- Exact stack-parametric CT leakage trace of `$aes{128,256}_gcm_bssl_open_inplace_entry`. -/
@[expose] public def aesGcmInplaceOpenEntryLeak (is256 : Bool)
    (buf cfg aad : BitVec 64) (aadLen : Nat) (src_ct_tag : BitVec 64)
    (ctLen tagLen maxOutLen : Nat) (ws : BitVec 64) : LeakTrace :=
  [.call "gcm_copy_bytes"] ++ gcmCopyBytesLeak buf src_ct_tag (ctLen + tagLen) ++
  [.call (if is256 then "aes256_gcm_bssl_open" else "aes128_gcm_bssl_open")] ++
  aesGcmBsslOpenValidLeak is256 buf cfg aad aadLen buf ctLen tagLen maxOutLen ws

/-- Exact in-place (`out = inp`) CT contract for `$gcm_gctr_core`. -/
@[expose] public def gcmGctrCoreInplaceCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [] :=
  fun (out, inp, len, rk_buf, j0_ws144, mid_rounds, ()) m tr Q _ =>
    out = inp ∧
    ∃ (n midN : Nat) (R : Mem 64 → Prop), n < 2 ^ 64 ∧ 1 ≤ midN ∧ midN ≤ 32 ∧
      len = BitVec.ofNat 64 n ∧ mid_rounds = BitVec.ofNat 64 midN ∧
      (region out n ⋆ region rk_buf (64 * (midN + 2)) ⋆ region j0_ws144 144 ⋆ R) m ∧
      ∀ m', (region out n ⋆ region rk_buf (64 * (midN + 2)) ⋆ region j0_ws144 144 ⋆ R) m' →
        Q () m' (tr ++ gcmGctrCoreLeak out out n rk_buf j0_ws144 midN)

/-- Disjunctive CT contract for `$gcm_gctr_core`: supports both disjoint and exact in-place. -/
@[expose] public def gcmGctrCoreBsslCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [] :=
  fun args m tr Q X =>
    aesGcmCtEnv.call "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] [] args m tr Q X ∨
    gcmGctrCoreInplaceCtSpec args m tr Q X

/-- CT contract for `$gcm_check_alias`: pure, 0 memory/branch leakage, exact boolean result. -/
@[expose] public def gcmCheckAliasCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (in_p, in_len, out_p, out_len, ()) m tr Q _ =>
    Q (if gcmCheckAliasB in_p in_len out_p out_len then 1#64 else 0#64, ()) m tr

/-- CT contract for `$gcm_ct_eq_n`: leakage depends only on `(pa, pb, n)`, never on tag bytes. -/
@[expose] public def gcmCtEqNCtSpec : SpecG LeakTrace [i64, i64, i64] [i64] :=
  fun (pa, pb, n, ()) m tr Q _ =>
    ∃ (len : Nat) (R : Mem 64 → Prop), len < 2 ^ 64 ∧ n = BitVec.ofNat 64 len ∧
      (region pa len ⋆ region pb len ⋆ R) m ∧
      ∀ (rc : BitVec 64) m', (region pa len ⋆ region pb len ⋆ R) m' →
        Q (rc, ()) m' (tr ++ gcmCtEqNLeak pa pb len)

/-- CT contract for `$gcm_copy_bytes`: leakage depends only on `(dst, src, len)`. -/
@[expose] public def gcmCopyBytesCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (dst, src, len, ()) m tr Q _ =>
    ∃ (n : Nat) (R : Mem 64 → Prop), n < 2 ^ 64 ∧ len = BitVec.ofNat 64 n ∧
      (region dst n ⋆ region src n ⋆ R) m ∧
      ∀ m', (region dst n ⋆ region src n ⋆ R) m' → Q () m' (tr ++ gcmCopyBytesLeak dst src n)

/-- Public-metadata + secret-key/IV config region predicate for BoringSSL AES-GCM CT specs. -/
@[expose] public def aesGcmBsslCfgCt (is256 : Bool) (cfg : BitVec 64)
    (nonceLen tagLen maxOutLen : Nat) : Mem 64 → Prop :=
  let keyBytes := if is256 then 32 else 16
  let ivOff : BitVec 64 := if is256 then 32#64 else 16#64
  let nlOff : BitVec 64 := if is256 then 44#64 else 28#64
  let tlOff : BitVec 64 := if is256 then 52#64 else 36#64
  let moOff : BitVec 64 := if is256 then 60#64 else 44#64
  region cfg keyBytes ⋆ region (cfg + ivOff) 12 ⋆
    word8Array (cfg + nlOff) [BitVec.ofNat 64 nonceLen] ⋆
    word8Array (cfg + tlOff) [BitVec.ofNat 64 tagLen] ⋆
    word8Array (cfg + moOff) [BitVec.ofNat 64 maxOutLen]

/-- Stack-parametric `ObsSem.ct` contract for `$aes{128,256}_gcm_bssl_seal` covering both
disjoint and exact in-place (`out = pt`) valid invocations. -/
@[expose] public def aesGcmBsslSealCtSpec (is256 : Bool) :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, cfg, aad, aad_len, pt, pt_len, ()) m tr Q _ =>
    ∃ (aadLen ptLen tagLen maxOutLen : Nat) (R : Mem 64 → Prop),
      1 ≤ tagLen ∧ tagLen ≤ 16 ∧ ptLen + tagLen ≤ maxOutLen ∧ maxOutLen < 2 ^ 64 ∧
      aadLen ≤ gcmMaxAadBytes ∧ ptLen ≤ gcmMaxPtBytes ∧
      aad_len = BitVec.ofNat 64 aadLen ∧ pt_len = BitVec.ofNat 64 ptLen ∧
      ( -- Disjoint valid seal
        (gcmCheckAliasB pt pt_len out (BitVec.ofNat 64 maxOutLen) = true ∧
          (region out maxOutLen ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
            region aad aadLen ⋆ region pt ptLen ⋆ R) m ∧
          ∀ (rc : BitVec 64) m' (ws : BitVec 64),
            (region out maxOutLen ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
              region aad aadLen ⋆ region pt ptLen ⋆ R) m' →
            Q (rc, ()) m'
              (tr ++ aesGcmBsslSealValidLeak is256 out cfg aad aadLen pt ptLen tagLen ws)) ∨
        -- Exact in-place (out = pt) valid seal
        (out = pt ∧
          (region out maxOutLen ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
            region aad aadLen ⋆ R) m ∧
          ∀ (rc : BitVec 64) m' (ws : BitVec 64),
            (region out maxOutLen ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
              region aad aadLen ⋆ R) m' →
            Q (rc, ()) m'
              (tr ++ aesGcmBsslSealValidLeak is256 out cfg aad aadLen out ptLen tagLen ws)) )

/-- Stack-parametric `ObsSem.ct` contract for `$aes{128,256}_gcm_bssl_open` covering both
disjoint and exact in-place (`out = ct_tag`) valid invocations. -/
@[expose] public def aesGcmBsslOpenCtSpec (is256 : Bool) :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, cfg, aad, aad_len, ct_tag, ct_tag_len, ()) m tr Q _ =>
    ∃ (aadLen ctLen tagLen maxOutLen : Nat) (R : Mem 64 → Prop),
      1 ≤ tagLen ∧ tagLen ≤ 16 ∧ ctLen ≤ maxOutLen ∧ maxOutLen < 2 ^ 64 ∧
      aadLen ≤ gcmMaxAadBytes ∧ ctLen ≤ gcmMaxPtBytes ∧
      aad_len = BitVec.ofNat 64 aadLen ∧ ct_tag_len = BitVec.ofNat 64 (ctLen + tagLen) ∧
      ( -- Disjoint valid open
        (gcmCheckAliasB ct_tag ct_tag_len out (BitVec.ofNat 64 maxOutLen) = true ∧
          (region out maxOutLen ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
            region aad aadLen ⋆ region ct_tag (ctLen + tagLen) ⋆ R) m ∧
          ∀ (rc : BitVec 64) m' (ws : BitVec 64),
            (region out maxOutLen ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
              region aad aadLen ⋆ region ct_tag (ctLen + tagLen) ⋆ R) m' →
            Q (rc, ()) m'
              (tr ++ aesGcmBsslOpenValidLeak is256 out cfg aad aadLen ct_tag ctLen tagLen
                maxOutLen ws)) ∨
        -- Exact in-place (out = ct_tag) valid open
        (out = ct_tag ∧ ∃ totalLen : Nat,
          ctLen + tagLen ≤ totalLen ∧ maxOutLen ≤ totalLen ∧ totalLen ≤ 2 ^ 64 ∧
          (region out totalLen ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
            region aad aadLen ⋆ R) m ∧
          ∀ (rc : BitVec 64) m' (ws : BitVec 64),
            (region out totalLen ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
              region aad aadLen ⋆ R) m' →
            Q (rc, ()) m'
              (tr ++ aesGcmBsslOpenValidLeak is256 out cfg aad aadLen out ctLen tagLen
                maxOutLen ws)) )

/-- Stack-parametric `ObsSem.ct` contract for `$aes{128,256}_gcm_bssl_open_inplace_entry`. -/
@[expose] public def aesGcmInplaceOpenEntryCtSpec (is256 : Bool) :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (buf, cfg, aad, aad_len, src_ct_tag, ct_tag_len, ()) m tr Q _ =>
    ∃ (aadLen ctLen tagLen maxOutLen : Nat) (R : Mem 64 → Prop),
      1 ≤ tagLen ∧ tagLen ≤ 16 ∧ ctLen ≤ maxOutLen ∧ maxOutLen ≤ ctLen + tagLen ∧
      aadLen ≤ gcmMaxAadBytes ∧ ctLen ≤ gcmMaxPtBytes ∧
      aad_len = BitVec.ofNat 64 aadLen ∧ ct_tag_len = BitVec.ofNat 64 (ctLen + tagLen) ∧
      (region buf (ctLen + tagLen) ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
        region aad aadLen ⋆ region src_ct_tag (ctLen + tagLen) ⋆ R) m ∧
      ∀ (rc : BitVec 64) m' (ws : BitVec 64),
        (region buf (ctLen + tagLen) ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
          region aad aadLen ⋆ region src_ct_tag (ctLen + tagLen) ⋆ R) m' →
        Q (rc, ()) m'
          (tr ++ aesGcmInplaceOpenEntryLeak is256 buf cfg aad aadLen src_ct_tag
            ctLen tagLen maxOutLen ws)

/-- Complete `29`-function DOIT constant-time environment for `aesGcmBsslMod`. -/
@[expose] public noncomputable def aesGcmBsslCtEnv : WpEnvG LeakTrace where
  call f as rs :=
    if f == "gcm_gctr_core" then
      ctEnvEntry [i64, i64, i64, i64, i64, i64] [] gcmGctrCoreBsslCtSpec as rs
    else if f == "gcm_check_alias" then
      ctEnvEntry [i64, i64, i64, i64] [i64] gcmCheckAliasCtSpec as rs
    else if f == "gcm_ct_eq_n" then
      ctEnvEntry [i64, i64, i64] [i64] gcmCtEqNCtSpec as rs
    else if f == "gcm_copy_bytes" then
      ctEnvEntry [i64, i64, i64] [] gcmCopyBytesCtSpec as rs
    else if f == "aes128_gcm_bssl_seal" then
      ctEnvEntry [i64, i64, i64, i64, i64, i64] [i64] (aesGcmBsslSealCtSpec false) as rs
    else if f == "aes128_gcm_bssl_open" then
      ctEnvEntry [i64, i64, i64, i64, i64, i64] [i64] (aesGcmBsslOpenCtSpec false) as rs
    else if f == "aes256_gcm_bssl_seal" then
      ctEnvEntry [i64, i64, i64, i64, i64, i64] [i64] (aesGcmBsslSealCtSpec true) as rs
    else if f == "aes256_gcm_bssl_open" then
      ctEnvEntry [i64, i64, i64, i64, i64, i64] [i64] (aesGcmBsslOpenCtSpec true) as rs
    else if f == "aes128_gcm_bssl_open_inplace_entry" then
      ctEnvEntry [i64, i64, i64, i64, i64, i64] [i64] (aesGcmInplaceOpenEntryCtSpec false) as rs
    else if f == "aes256_gcm_bssl_open_inplace_entry" then
      ctEnvEntry [i64, i64, i64, i64, i64, i64] [i64] (aesGcmInplaceOpenEntryCtSpec true) as rs
    else aesGcmCtEnv.call f as rs

/-! ## 2. Shared CT Helpers (`Refines`, Stack Workspace, `callExpandKeyK`, `gcmInitWsK`) -/

private theorem bsslCtEnv_check_alias :
    aesGcmBsslCtEnv.call "gcm_check_alias" [i64, i64, i64, i64] [i64] = gcmCheckAliasCtSpec := by
  dsimp only [aesGcmBsslCtEnv, ctEnvEntry]
  rw [ite_eq_right (by decide), ite_eq_left (by decide), dite_eq_left ⟨rfl, rfl⟩]

private theorem aesGcmCtEnv_refines_bssl : aesGcmCtEnv.Refines aesGcmBsslCtEnv := by
  intro f as rs args m tr Q X h
  dsimp only [aesGcmBsslCtEnv]
  cases h1 : (f == "gcm_gctr_core")
  · cases h2 : (f == "gcm_check_alias")
    · cases h3 : (f == "gcm_ct_eq_n")
      · cases h4 : (f == "gcm_copy_bytes")
        · cases h5 : (f == "aes128_gcm_bssl_seal")
          · cases h6 : (f == "aes128_gcm_bssl_open")
            · cases h7 : (f == "aes256_gcm_bssl_seal")
              · cases h8 : (f == "aes256_gcm_bssl_open")
                · cases h9 : (f == "aes128_gcm_bssl_open_inplace_entry")
                  · cases h10 : (f == "aes256_gcm_bssl_open_inplace_entry")
                    · exact h
                    · rw [eq_of_beq h10] at h; exact False.elim h
                  · rw [eq_of_beq h9] at h; exact False.elim h
                · rw [eq_of_beq h8] at h; exact False.elim h
              · rw [eq_of_beq h7] at h; exact False.elim h
            · rw [eq_of_beq h6] at h; exact False.elim h
          · rw [eq_of_beq h5] at h; exact False.elim h
        · rw [eq_of_beq h4] at h; exact False.elim h
      · rw [eq_of_beq h3] at h; exact False.elim h
    · rw [eq_of_beq h2] at h; exact False.elim h
  · rw [eq_of_beq h1] at h ⊢
    rw [show aesGcmCtEnv.call "gcm_gctr_core" as rs =
      ctEnvEntry [i64, i64, i64, i64, i64, i64] [] _ as rs from rfl] at h
    simp only [↓reduceIte, ctEnvEntry] at h ⊢
    by_cases heq : as = [i64, i64, i64, i64, i64, i64] ∧ rs = []
    · rw [dite_eq_left heq] at h ⊢
      rcases heq with ⟨rfl, rfl⟩
      exact Or.inl h
    · rw [dite_eq_right heq] at h; exact False.elim h

private theorem ct_sep_bytes_to_region {P : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {n : Nat} {m m_all : Mem 64} (hlen : bs.length = n) (hm : P m)
    (hall : (Eq m ⋆ bytes p bs) m_all) :
    (region p n ⋆ P) m_all := by
  have h1 : (P ⋆ bytes p bs) m_all := sep_mono (fun _ heq => heq ▸ hm) hall
  have h2 : (bytes p bs ⋆ P) m_all := sep_ac h1
  exact sep_mono (fun _ hb => ⟨bs, hlen, hb.symm⟩) h2

private theorem ct_sep_region_reclaim {P : Mem 64 → Prop} {p : BitVec 64} {sz : Nat}
    {m_out : Mem 64} (h : (P ⋆ region p sz) m_out) :
    ∃ m', (Eq m' ⋆ region p sz) m_out ∧ P m' := by
  rw [sep_iff] at h
  obtain ⟨m1, m2, hu, hd, hP, hR⟩ := h
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩, hP⟩

private theorem ct_bv64_eq_const_iff (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) :
    CmpOp.eq.evalBits (BitVec.ofNat 64 x) (BitVec.ofNat 64 k) = decide (x = k) := by
  rw [CmpOp.evalBits, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hnat := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hk] at hnat

private theorem ct_bv64_ult_const_iff (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) :
    CmpOp.ult.evalBits (BitVec.ofNat 64 x) (BitVec.ofNat 64 k) = decide (x < k) := by
  rw [CmpOp.evalBits, Bool.eq_iff_iff, decide_eq_true_eq, BitVec.ult_iff_toNat_lt,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hk]

private theorem ct_bv64_ugt_const_iff (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) :
    CmpOp.ugt.evalBits (BitVec.ofNat 64 x) (BitVec.ofNat 64 k) = decide (k < x) := by
  rw [CmpOp.evalBits, Bool.eq_iff_iff, decide_eq_true_eq, BitVec.ult_iff_toNat_lt,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hk]

private theorem ct_bv64_ne_const_iff (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) :
    CmpOp.ne.evalBits (BitVec.ofNat 64 x) (BitVec.ofNat 64 k) = decide (x ≠ k) := by
  rw [CmpOp.evalBits, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hk]

private theorem ct_ws_region_split (is256 : Bool) (ws : BitVec 64) :
    let rkN := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
    let workBytes := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
    region ws workBytes =
      (region ws 16 ⋆ region (ws + 16#64) rkN ⋆
        region (ws + 16#64 + BitVec.ofNat 64 rkN) 144 ⋆
        region (ws + 16#64 + BitVec.ofNat 64 rkN + 144#64) 80) := by
  dsimp only; cases is256
  · simp only [Bool.false_eq_true, ite_false, aes128GcmRkBytes, aes128GcmOpenWorkBytes]
    rw [show (944 : Nat) = 16 + (704 + (144 + 80)) from rfl,
      region_split (a := ws) (n1 := 16) (n2 := 704 + (144 + 80)) (by decide),
      region_split (a := ws + 16#64) (n1 := 704) (n2 := 144 + 80) (by decide),
      region_split (a := ws + 16#64 + 704#64) (n1 := 144) (n2 := 80) (by decide)]
    ac_rfl
  · simp only [ite_true, aes256GcmRkBytes, aes256GcmOpenWorkBytes]
    rw [show (1200 : Nat) = 16 + (960 + (144 + 80)) from rfl,
      region_split (a := ws) (n1 := 16) (n2 := 960 + (144 + 80)) (by decide),
      region_split (a := ws + 16#64) (n1 := 960) (n2 := 144 + 80) (by decide),
      region_split (a := ws + 16#64 + 960#64) (n1 := 144) (n2 := 80) (by decide)]
    ac_rfl

private theorem bssl_callExpandKeyK_ct {rs : List Ty} (is256 : Bool) (rk_buf key_ptr : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace}
    (hm : (region rk_buf (if is256 then aes256GcmRkBytes else aes128GcmRkBytes) ⋆
      region key_ptr (if is256 then 32 else 16) ⋆ R) m)
    (k : Expr Val (ContG LeakTrace) rs)
    (hk : ∀ m', (region rk_buf (if is256 then aes256GcmRkBytes else aes128GcmRkBytes) ⋆
        region key_ptr (if is256 then 32 else 16) ⋆ R) m' →
      wpGen ObsSem.ct aesGcmBsslCtEnv Q X k m' (tr ++
        if is256 then [.call "aes256_expand_key"] ++ aes256ExpandKeyLeak rk_buf key_ptr
        else [.call "aes128_expand_key"] ++ aes128ExpandKeyLeak rk_buf key_ptr)) :
    wpGen ObsSem.ct aesGcmBsslCtEnv Q X (callExpandKeyK is256 rk_buf key_ptr k) m tr := by
  cases is256
  · exact wpGen_ct_call_has (fun _ m' tr' =>
        (region rk_buf aes128GcmRkBytes ⋆ region key_ptr 16 ⋆ R) m' ∧
        tr' = (tr ++ [.call "aes128_expand_key"]) ++ aes128ExpandKeyLeak rk_buf key_ptr)
      ⟨R, hm, fun m' hm' => ⟨hm', rfl⟩⟩
      fun () m' _ ⟨hm', htr'⟩ => by simpa [htr', List.append_assoc] using hk m' hm'
  · exact wpGen_ct_call_has (fun _ m' tr' =>
        (region rk_buf aes256GcmRkBytes ⋆ region key_ptr 32 ⋆ R) m' ∧
        tr' = (tr ++ [.call "aes256_expand_key"]) ++ aes256ExpandKeyLeak rk_buf key_ptr)
      ⟨R, hm, fun m' hm' => ⟨hm', rfl⟩⟩
      fun () m' _ ⟨hm', htr'⟩ => by simpa [htr', List.append_assoc] using hk m' hm'

private theorem bssl_gcmInitWsK_ct {rs : List Ty} (iv12 rk_buf j0_ws tag_ws : BitVec 64)
    (midN : Nat) (hge1 : 1 ≤ midN) (hle32 : midN ≤ 32) {R : Mem 64 → Prop} {m : Mem 64}
    {tr : LeakTrace} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (hm : (region iv12 12 ⋆ region rk_buf (64 * (midN + 2)) ⋆ region j0_ws 144 ⋆
      region tag_ws 80 ⋆ R) m)
    (k : Expr Val (ContG LeakTrace) rs)
    (hk : ∀ m', (region iv12 12 ⋆ region rk_buf (64 * (midN + 2)) ⋆ region j0_ws 144 ⋆
        region tag_ws 80 ⋆ R) m' →
      wpGen ObsSem.ct aesGcmBsslCtEnv Q X k m'
        (tr ++ gcmInitWsLeak iv12 rk_buf j0_ws tag_ws midN)) :
    wpGen ObsSem.ct aesGcmBsslCtEnv Q X
      (gcmInitWsK iv12 rk_buf j0_ws tag_ws (BitVec.ofNat 64 midN) k) m tr := by
  let in64 := j0_ws + 16; let out64 := j0_ws + 80
  have hmIv : (region iv12 12 ⋆ (region rk_buf (64 * (midN + 2)) ⋆ region j0_ws 144 ⋆
      region tag_ws 80 ⋆ R)) m := by framecalc using hm
  obtain ⟨iv0, hiv0⟩ := load_region_bits (b := 8) (by decide) (off := 0)
    (by decide) (by decide) hmIv
  obtain ⟨iv8, hiv8⟩ := load_region_bits (b := 4) (by decide) (off := 8)
    (by decide) (by decide) hmIv
  simp only [BitVec.add_zero] at hiv0
  have stI (b : Nat) {v : BitVec (8 * b)} {off : Nat} {m' : Mem 64}
      (hb : (Ty.bits (8 * b)).bytes ≤ 2 ^ 64) (hoff : 16 + off + b ≤ 144)
      (h' : (region j0_ws 144 ⋆ (region iv12 12 ⋆ region rk_buf (64 * (midN + 2)) ⋆
        region tag_ws 80 ⋆ R)) m') :=
    store_region_bits (b := b) v hb (off := 16 + off) (by omega) (by decide) h'
  have hmJ : (region j0_ws 144 ⋆ (region iv12 12 ⋆ region rk_buf (64 * (midN + 2)) ⋆
      region tag_ws 80 ⋆ R)) m := by framecalc using hm
  obtain ⟨s0, hm1⟩ := stI 8 (v := 0#64) (off := 0) (by decide) (by decide) hmJ
  obtain ⟨s1, hm2⟩ := stI 8 (v := 0#64) (off := 8) (by decide) (by decide) hm1
  obtain ⟨s2, hm3⟩ := stI 8 (v := iv0) (off := 16) (by decide) (by decide) hm2
  obtain ⟨s3, hm4⟩ := stI 4 (v := iv8) (off := 24) (by decide) (by decide) hm3
  obtain ⟨s4, hm5⟩ := stI 4 (v := 0x01000000#32) (off := 28) (by decide) (by decide) hm4
  obtain ⟨s5, hm6⟩ := stI 8 (v := 0#64) (off := 32) (by decide) (by decide) hm5
  obtain ⟨s6, hm7⟩ := stI 8 (v := 0#64) (off := 40) (by decide) (by decide) hm6
  obtain ⟨s7, hm8⟩ := stI 8 (v := 0#64) (off := 48) (by decide) (by decide) hm7
  obtain ⟨s8, hm9⟩ := stI 8 (v := 0#64) (off := 56) (by decide) (by decide) hm8
  simp only [Nat.add_zero] at s0 s1 s2 s3 s4 s5 s6 s7 s8 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9
  simp only [← bv64_add_assoc_ofNat] at s1 s2 s3 s4 s5 s6 s7 s8 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9
  dsimp only [gcmInitWsK]; t_ct_unfold
  refine ⟨iv0, hiv0, iv8, hiv8, s0, s1, s2, s3, s4, s5, s6, s7, s8, ?_⟩
  refine ct_call_inv (fun m2 => (region iv12 12 ⋆ region rk_buf (64 * (midN + 2)) ⋆
      region j0_ws 144 ⋆ region tag_ws 80 ⋆ R) m2) (aesEncrypt4RoundsLeak out64 rk_buf in64 midN)
    ⟨midN, _, hge1, hle32, rfl,
      by dsimp only [vals, Arg.val]; rw [region144_split j0_ws] at hm9; framecalc using hm9,
      fun m2 hm2 => ⟨by
        dsimp only [vals, Arg.val] at hm2
        rw [region144_split j0_ws]; framecalc using hm2, rfl⟩⟩
    fun () m2 hm2 => ?_
  have hmOut : (region out64 64 ⋆ (region j0_ws 16 ⋆ region in64 64 ⋆ region iv12 12 ⋆
      region rk_buf (64 * (midN + 2)) ⋆ region tag_ws 80 ⋆ R)) m2 := by
    rw [region144_split j0_ws] at hm2; framecalc using hm2
  have ldO := fun off (h : off + 8 ≤ 64) =>
    load_region_bits (b := 8) (by decide) (off := off) h (by decide) hmOut
  obtain ⟨l0, hl0⟩ := ldO 0 (by decide); obtain ⟨l1, hl1⟩ := ldO 8 (by decide)
  obtain ⟨l2, hl2⟩ := ldO 16 (by decide); obtain ⟨l3, hl3⟩ := ldO 24 (by decide)
  simp only [BitVec.add_zero] at hl0
  obtain ⟨t0, t1, hm4⟩ := store2x64_reg l0 l1 (by decide) (by decide) (by
    framecalc using hm2 : (region tag_ws 80 ⋆ (region iv12 12 ⋆ region rk_buf (64 * (midN + 2)) ⋆
      region j0_ws 144 ⋆ R)) m2)
  have stT := fun off v {m'} (h : off + 8 ≤ 80) (hm' : (region tag_ws 80 ⋆
      (region iv12 12 ⋆ region rk_buf (64 * (midN + 2)) ⋆ region j0_ws 144 ⋆ R)) m') =>
    store_region_bits (b := 8) v (by decide) (off := off) h (by decide) hm'
  obtain ⟨t2, hm5⟩ := stT 16 l2 (by decide) hm4; obtain ⟨t3, hm6⟩ := stT 24 l3 (by decide) hm5
  have stJ := fun b off v {m'} hb (h : off + b ≤ 144) (hm' : (region j0_ws 144 ⋆
      (region tag_ws 80 ⋆ region iv12 12 ⋆ region rk_buf (64 * (midN + 2)) ⋆ R)) m') =>
    store_region_bits (b := b) v hb (off := off) h (by decide) hm'
  have hm6Perm : (region j0_ws 144 ⋆ (region tag_ws 80 ⋆ region iv12 12 ⋆
      region rk_buf (64 * (midN + 2)) ⋆ R)) _ := sep_ac hm6
  obtain ⟨j0, hm7⟩ := stJ 8 0 iv0 (by decide) (by decide) hm6Perm
  simp only [BitVec.add_zero] at j0 hm7
  obtain ⟨j1, hm8⟩ := stJ 4 8 iv8 (by decide) (by decide) hm7
  obtain ⟨j2, hm9⟩ := stJ 4 12 0x02000000#32 (by decide) (by decide) hm8
  t_ct_unfold; refine ⟨l0, hl0, l1, hl1, l2, hl2, l3, hl3, t0, t1, t2, t3, j0, j1, j2, ?_⟩
  simpa [gcmInitWsLeak, in64, out64, List.append_assoc] using hk _ (by framecalc using hm9)

/-! ## 3. Helper Function CT Proofs, `Func.IsCT`, & Noninterference -/

/-- CT soundness of `$gcm_check_alias` (0 branches, 0 memory accesses). -/
public theorem gcmCheckAlias_ct (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, gcmCheckAliasCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct Γ gcmCheckAliasFn.body args m tr Q X := by
  rintro ⟨in_p, in_len, out_p, out_len, ⟨⟩⟩ m tr Q X hQ
  dsimp only [Func.wpGen, gcmCheckAliasFn, gcmCheckAliasBody]; t_ct_unfold
  have h : (if in_p = out_p then (1#64 : BitVec 64)
      else if in_len = 0#64 then 1#64
      else if out_len = 0#64 then 1#64
      else if in_p.ult out_p = true then
        (if in_len.ule (out_p - in_p) = true then 1#64 else 0#64)
      else (if out_len.ule (in_p - out_p) = true then 1#64 else 0#64)) =
      if gcmCheckAliasB in_p in_len out_p out_len then 1#64 else 0#64 := by
    unfold gcmCheckAliasB
    have h1 : (in_p == out_p) = decide (in_p = out_p) := by cases hh : (in_p == out_p) <;> simp_all
    have h2 : (in_len == 0#64) = decide (in_len = 0#64) := by
      cases hh : (in_len == 0#64) <;> simp_all
    have h3 : (out_len == 0#64) = decide (out_len = 0#64) := by
      cases hh : (out_len == 0#64) <;> simp_all
    rw [h1, h2, h3]
    by_cases e1 : in_p = out_p <;> by_cases e2 : in_len = 0#64 <;> by_cases e3 : out_len = 0#64 <;>
      cases c4 : in_p.ult out_p <;> cases c5 : in_len.ule (out_p - in_p) <;>
      cases c6 : out_len.ule (in_p - out_p) <;> simp [e1, e2, e3]
  dsimp only [gcmCheckAliasCtSpec] at hQ
  simp only [CmpOp.evalBits, decide_eq_true_eq]
  exact h ▸ hQ

/-- SmoothCT `Func.IsCT` for `$gcm_check_alias` (constant empty trace `[]`). -/
public theorem gcmCheckAlias_isCT :
    Func.IsCT (Pub := Unit) (Sec := (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) × Mem 64)
      aesGcmBsslCtEnv gcmCheckAliasFn.body
      (fun _ s => (s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2, ()))
      (fun _ s => s.2)
      (fun _ _ => True)
      (fun _ => gcmCheckAliasLeak) := by
  rintro ⟨⟩ ⟨⟨in_p, in_len, out_p, out_len⟩, m⟩ tr₀ _
  exact gcmCheckAlias_ct aesGcmBsslCtEnv _ m tr₀ _ _
    (by simp [gcmCheckAliasCtSpec, gcmCheckAliasLeak])

/-- Two-run noninterference for `$gcm_check_alias`. -/
public theorem gcmCheckAlias_noninterference
    (args₁ args₂ : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (m₁ m₂ : Mem 64) :
    ∃ L : LeakTrace,
      gcmCheckAliasFn.body.wpGen ObsSem.ct aesGcmBsslCtEnv
        (args₁.1, args₁.2.1, args₁.2.2.1, args₁.2.2.2, ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      gcmCheckAliasFn.body.wpGen ObsSem.ct aesGcmBsslCtEnv
        (args₂.1, args₂.2.1, args₂.2.2.1, args₂.2.2.2, ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := ()) gcmCheckAlias_isCT (sec₁ := (args₁, m₁))
    (sec₂ := (args₂, m₂)) trivial trivial

/-- CT soundness of `$gcm_ct_eq_n` (0 branches on tag bytes). -/
public theorem gcmCtEqN_ct (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, gcmCtEqNCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct Γ gcmCtEqNFn.body args m tr Q X := by
  rintro ⟨pa, pb, n, ⟨⟩⟩ m tr₀ Q X ⟨len, R, hlenLt, rfl, hm, hQ⟩
  let Inv := fun m' : Mem 64 => (region pa len ⋆ region pb len ⋆ R) m'
  dsimp only [Func.wpGen, gcmCtEqNFn, gcmCtEqNBody]; t_ct_unfold
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
    ct_bv64_eq_const_iff len 0 hlenLt (by decide)]
  rcases Nat.eq_zero_or_pos len with rfl | hpos
  · refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    simpa [gcmCtEqNLeak, List.append_assoc] using hQ 1#64 m hm
  · have hdec0 : decide (len = 0) = false := decide_eq_false (Nat.ne_of_gt hpos)
    rw [hdec0]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    let body : Nat → LeakTrace := fun k =>
      [.load i8 (pa + BitVec.ofNat 64 k), .load i8 (pb + BitVec.ofNat 64 k)]
    refine wpGen_ct_loop_break_group
      (fun (_, ()) m' tr' => Inv m' ∧ tr' = tr₀ ++ [.branch false] ++ doWhileLeak 0 len body)
      (fun rem (i, _, ()) m' tr' => ∃ k : Nat, k < len ∧ rem = len - 1 - k ∧
        i = BitVec.ofNat 64 k ∧ Inv m' ∧
        tr' = (tr₀ ++ [.branch false]) ++ iterLeak 0 k fun j =>
          body j ++ [.branch (decide (j + 1 < len))])
      (fun _ (fdiff, ()) m' tr' ⟨hm', htr'⟩ => by
        dsimp only [Blocks.get_here]; t_ct_unfold
        simpa [htr', gcmCtEqNLeak, body, hdec0, Nat.ne_of_gt hpos, List.append_assoc]
          using hQ _ m' hm')
      ?_ (fun B L _ hL => by
        t_ct_unfold
        exact hL (len - 1) (0#64, 0#64, ()) m _
          ⟨0, hpos, by omega, rfl, hm, by simp [iterLeak]⟩)
    rintro B L rem ⟨i, diff, ⟨⟩⟩ m' tr' hB hL ⟨k, hk, _, rfl, hm', htr'⟩
    dsimp only [Blocks.get_here]; t_ct_unfold
    obtain ⟨va, hva⟩ := load_region_bits (b := 1) (by decide) (off := k) (by omega) (by omega)
      (by dsimp only [Inv] at hm'; framecalc using hm' : (region pa len ⋆ (region pb len ⋆ R)) m')
    obtain ⟨vb, hvb⟩ := load_region_bits (b := 1) (by decide) (off := k) (by omega) (by omega)
      (by dsimp only [Inv] at hm'; framecalc using hm' : (region pb len ⋆ (region pa len ⋆ R)) m')
    refine ⟨va, hva, vb, hvb, ?_⟩
    rw [bv64_add1_ult (i := k) (by omega) (BitVec.ofNat 64 len),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt,
      show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) from (BitVec.ofNat_add k 1).symm]
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hk1 : k + 1 < len := of_decide_eq_true hlt
      rw [hlt]
      refine hL (len - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), _, ()) m' _ (by omega)
        ⟨k + 1, hk1, by omega, rfl, hm', ?_⟩
      have hs := doWhileLeak_step (tr₀ ++ [.branch false]) 0 k len body hk1
      simp only [Nat.zero_add] at hs
      rw [htr']; simpa only [body, List.append_assoc, List.cons_append, List.nil_append] using hs
    · have heq : k + 1 = len := by have := of_decide_eq_false hge; omega
      rw [hge]
      refine hB (_, ()) m' _ ⟨hm', ?_⟩
      have hl := doWhileLeak_last (tr₀ ++ [.branch false]) 0 k len body heq
      simp only [Nat.zero_add] at hl
      rw [htr']; simpa only [body, List.append_assoc, List.cons_append, List.nil_append] using hl

/-- SmoothCT `Func.IsCT` for `$gcm_ct_eq_n`. -/
public theorem gcmCtEqN_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × Nat) (Sec := Mem 64)
      aesGcmBsslCtEnv gcmCtEqNFn.body
      (fun (pa, pb, n) _ => (pa, pb, BitVec.ofNat 64 n, ()))
      (fun _ m => m)
      (fun (pa, pb, n) m => n < 2 ^ 64 ∧ ∃ R, (region pa n ⋆ region pb n ⋆ R) m)
      (fun (pa, pb, n) => gcmCtEqNLeak pa pb n) := by
  rintro ⟨pa, pb, n⟩ m tr₀ ⟨hnLt, R, hm⟩
  exact gcmCtEqN_ct aesGcmBsslCtEnv _ m tr₀ _ _ ⟨n, R, hnLt, rfl, hm, fun _ _ _ => rfl⟩

/-- Two-run noninterference for `$gcm_ct_eq_n` (tag values cannot leak). -/
public theorem gcmCtEqN_noninterference (pa pb : BitVec 64) (n : Nat) {m₁ m₂ : Mem 64}
    (hv₁ : n < 2 ^ 64 ∧ ∃ R, (region pa n ⋆ region pb n ⋆ R) m₁)
    (hv₂ : n < 2 ^ 64 ∧ ∃ R, (region pa n ⋆ region pb n ⋆ R) m₂) :
    ∃ L : LeakTrace,
      gcmCtEqNFn.body.wpGen ObsSem.ct aesGcmBsslCtEnv (pa, pb, BitVec.ofNat 64 n, ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      gcmCtEqNFn.body.wpGen ObsSem.ct aesGcmBsslCtEnv (pa, pb, BitVec.ofNat 64 n, ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := (pa, pb, n)) gcmCtEqN_isCT hv₁ hv₂

/-- CT soundness of `$gcm_copy_bytes`. -/
public theorem gcmCopyBytes_ct (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, gcmCopyBytesCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct Γ gcmCopyBytesFn.body args m tr Q X := by
  rintro ⟨dst, src, len, ⟨⟩⟩ m tr₀ Q X ⟨n, R, hnLt, rfl, hm, hQ⟩
  let Inv := fun m' : Mem 64 => (region dst n ⋆ region src n ⋆ R) m'
  dsimp only [Func.wpGen, gcmCopyBytesFn, gcmCopyBytesBody]; t_ct_unfold
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
    ct_bv64_eq_const_iff n 0 hnLt (by decide)]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    simpa [gcmCopyBytesLeak, List.append_assoc] using hQ m hm
  · have hdec0 : decide (n = 0) = false := decide_eq_false (Nat.ne_of_gt hpos)
    rw [hdec0]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    have hne0 : BitVec.ofNat 64 n ≠ 0#64 := fun h => by
      have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt] at h1
      have h0t : (0#64 : BitVec 64).toNat = 0 := rfl; rw [h0t] at h1; omega
    let body : Nat → LeakTrace := fun k =>
      [.load i8 (src + BitVec.ofNat 64 k), .store i8 (dst + BitVec.ofNat 64 k)]
    refine wpGen_ct_doWhile_u64 Inv (BitVec.ofNat 64 n) (fun _ => ()) body hne0 hm ?_
      (fun _ _ hL => by t_ct_unfold; exact hL) ?_
    · intro _ mEnd hmEnd; dsimp only [Blocks.get_here]; t_ct_unfold
      simpa [gcmCopyBytesLeak, body, hdec0, Nat.ne_of_gt hpos, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hnLt, List.append_assoc] using hQ mEnd hmEnd
    · intro _ _ i mL trL hi hmL hkX
      have hi' : i < n := by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt] using hi
      obtain ⟨b, hb⟩ := load_region_bits (b := 1) (by decide) (off := i) (by omega) (by omega)
        (by dsimp only [Inv] at hmL; framecalc using hmL : (region src n ⋆ (region dst n ⋆ R)) mL)
      obtain ⟨hok, hmL'⟩ := store_region_bits (b := 1) b (by decide) (off := i)
        (by omega) (by omega)
        (by dsimp only [Inv] at hmL; framecalc using hmL : (region dst n ⋆ (region src n ⋆ R)) mL)
      dsimp only [Blocks.get_here]; t_ct_unfold
      exact ⟨b, hb, hok, hkX _ _ (by dsimp only [Inv]; framecalc using hmL')
        (by simp [body, List.append_assoc])⟩

/-! ## 4. In-Place `$gcm_gctr_core` CT Proof & Disjunctive `gcmGctrCoreBssl_ct` -/

private theorem bssl_gcmGctrCore_init_ct {j0_ws144 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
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
    store_region_bits (b := b) v hb (off := 16 + off) (by omega) (by decide) h'
  obtain ⟨ok16, hm1⟩ := stI 8 (v := v0) (off := 0) (by decide) (by decide) hm
  obtain ⟨ok24, hm2⟩ := stI 4 (v := v8) (off := 8) (by decide) (by decide) hm1
  obtain ⟨ok32, hm3⟩ := stI 8 (v := 0#64) (off := 16) (by decide) (by decide) hm2
  obtain ⟨ok40, hm4⟩ := stI 8 (v := 0#64) (off := 24) (by decide) (by decide) hm3
  obtain ⟨ok48, hm5⟩ := stI 8 (v := 0#64) (off := 32) (by decide) (by decide) hm4
  obtain ⟨ok56, hm6⟩ := stI 8 (v := 0#64) (off := 40) (by decide) (by decide) hm5
  obtain ⟨ok64, hm7⟩ := stI 8 (v := 0#64) (off := 48) (by decide) (by decide) hm6
  obtain ⟨ok72, hm8⟩ := stI 8 (v := 0#64) (off := 56) (by decide) (by decide) hm7
  simp only [Nat.add_zero] at ok16 ok24 ok32 ok40 ok48 ok56 ok64 ok72
  simp only [Nat.add_zero] at hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8
  simp only [← bv64_add_assoc_ofNat] at ok24 ok32 ok40 ok48 ok56 ok64 ok72
  simp only [← bv64_add_assoc_ofNat] at hm2 hm3 hm4 hm5 hm6 hm7 hm8
  exact ⟨v0, v8, v12, hv0, hv8, hv12, ok16, ok24, ok32, ok40, ok48, ok56, ok64, ok72, hm8⟩

/-- Exact in-place (`out = inp`) CT soundness for `$gcm_gctr_core`. -/
public theorem gcmGctrCore_inplace_ct :
    ∀ args m tr Q X, gcmGctrCoreInplaceCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmBsslCtEnv gcmGctrCoreFn.body args m tr Q X := by
  rintro ⟨out, inp, len, rk_buf, j0_ws144, mid_rounds, ⟨⟩⟩ m tr₀ Q X
    ⟨hEqPtr, n, midN, R, hnLt, hge1, hle32, rfl, rfl, hm, hQ⟩
  subst inp
  let Inv := fun m' : Mem 64 =>
    (region out n ⋆ region rk_buf (64 * (midN + 2)) ⋆ region j0_ws144 144 ⋆ R) m'
  dsimp only [Func.wpGen, gcmGctrCoreFn, gcmGctrCoreBody]; t_ct_unfold
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
    ct_bv64_eq_const_iff n 0 hnLt (by decide)]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    simpa [gcmGctrCoreLeak, List.append_assoc] using hQ m hm
  · have hdec0 : decide (n = 0) = false := decide_eq_false (Nat.ne_of_gt hpos)
    rw [hdec0]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    obtain ⟨v0, v8, v12, hv0, hv8, hv12, ok16, ok24, ok32, ok40, ok48, ok56, ok64, ok72, hm8⟩ :=
      bssl_gcmGctrCore_init_ct (by framecalc using hm : (region j0_ws144 144 ⋆
        (region out n ⋆ region rk_buf (64 * (midN + 2)) ⋆ R)) m)
    refine ⟨v0, hv0, v8, hv8, v12, hv12, ok16, ok24, ok32, ok40, ok48, ok56, ok64, ok72, ?_⟩
    let in64 := j0_ws144 + 16; let out64 := j0_ws144 + 80
    let trPre : LeakTrace := tr₀ ++
      [.branch false, .load i64 j0_ws144, .load i32 (j0_ws144 + 8), .load i32 (j0_ws144 + 12),
       .store i64 in64, .store i32 (in64 + 8), .store i64 (in64 + 16), .store i64 (in64 + 24),
       .store i64 (in64 + 32), .store i64 (in64 + 40), .store i64 (in64 + 48),
       .store i64 (in64 + 56)]
    let nChunks := (n + 15) / 16
    have hnChunksPos : 0 < nChunks := by omega
    let chunkBody : Nat → LeakTrace := fun k =>
      let off := 16 * k; let chunk := min (n - off) 16
      [.store i32 (in64 + 12), .call "aes_encrypt_4blocks_rounds"] ++
        aesEncrypt4RoundsLeak out64 rk_buf in64 midN ++
        doWhileLeak 0 chunk fun i =>
          [.load i8 ((out + BitVec.ofNat 64 off) + BitVec.ofNat 64 i),
           .load i8 (out64 + BitVec.ofNat 64 i),
           .store i8 ((out + BitVec.ofNat 64 off) + BitVec.ofNat 64 i)]
    refine wpGen_ct_loop_break_group
      (fun () m' tr' => Inv m' ∧ tr' = trPre ++ doWhileLeak 0 nChunks chunkBody)
      (fun remN (op, ip, rem, cctr, ()) m' tr' => ∃ k : Nat, k < nChunks ∧
        remN = nChunks - 1 - k ∧ op = out + BitVec.ofNat 64 (16 * k) ∧
        ip = out + BitVec.ofNat 64 (16 * k) ∧ rem = BitVec.ofNat 64 (n - 16 * k) ∧
        Inv m' ∧ tr' = trPre ++ iterLeak 0 k fun j =>
          chunkBody j ++ [.branch (decide (j + 1 < nChunks))])
      (fun _ () m' tr' ⟨hm', htr'⟩ => by
        dsimp only [Blocks.get_here]; t_ct_unfold
        have hr0 : (n == 0) = false := decide_eq_false (Nat.ne_of_gt hpos)
        simpa [htr', gcmGctrCoreLeak, trPre, in64, out64, nChunks, chunkBody, hr0,
          Nat.ne_of_gt hpos, List.append_assoc] using hQ m' hm')
      ?_ (fun B L _ hL => by
        t_ct_unfold
        refine hL (nChunks - 1) (out, out, BitVec.ofNat 64 n, bswapBits v12, ()) _ _
          ⟨0, hnChunksPos, by omega, by simp, by simp, by simp, ?_, ?_⟩
        · dsimp only [Inv]; framecalc using hm8
        · simp [trPre, in64, iterLeak, List.append_assoc])
    rintro B L remN ⟨op, ip, rem, cctr, ⟨⟩⟩ m' tr' hB hL ⟨k, hk, _, rfl, rfl, rfl, hm', htr'⟩
    dsimp only [Blocks.get_here]; t_ct_unfold
    have hremPos : 0 < n - 16 * k := by omega
    obtain ⟨okC, hmC⟩ := store_region_bits (b := 4) (bswapBits cctr) (by decide) (off := 28)
      (by decide) (by decide) (by dsimp only [Inv] at hm'; framecalc using hm' :
        (region j0_ws144 144 ⋆ (region out n ⋆ region rk_buf (64 * (midN + 2)) ⋆ R)) m')
    rw [show (28#64 : BitVec 64) = 16#64 + 12#64 from rfl, ← BitVec.add_assoc] at okC hmC
    refine ⟨okC, ?_⟩
    have hmCall : (region out64 64 ⋆ region rk_buf (64 * (midN + 2)) ⋆ region in64 64 ⋆
        (region j0_ws144 16 ⋆ region out n ⋆ R))
        (storeMem m' i32 (in64 + 12#64) (bswapBits cctr)) := by
      rw [region144_split j0_ws144] at hmC; framecalc using hmC
    refine ct_call_inv Inv (aesEncrypt4RoundsLeak out64 rk_buf in64 midN)
      (by dsimp only [vals, Arg.val]
          exact ⟨midN, _, hge1, hle32, rfl, hmCall, fun m2 hm2 => ⟨by
            dsimp only [Inv]; rw [region144_split j0_ws144]; framecalc using hm2, rfl⟩⟩)
      fun () m2 hm2 => ?_
    t_ct_unfold; let ch := min (n - 16 * k) 16
    have hlt : CmpOp.ult.evalBits (BitVec.ofNat 64 (n - 16 * k)) 16#64 =
        decide (n - 16 * k < 16) :=
      ct_bv64_ult_const_iff (n - 16 * k) 16 (by omega) (by decide)
    simp only [hlt]
    have hchEq : (if decide (n - 16 * k < 16) = true
        then BitVec.ofNat 64 (n - 16 * k) else 16#64) = BitVec.ofNat 64 ch := by
      by_cases h : n - 16 * k < 16
      · simp [ch, h, Nat.min_eq_left (by omega : n - 16 * k ≤ 16)]
      · simp [ch, h, Nat.min_eq_right (by omega : 16 ≤ n - 16 * k)]
    simp only [hchEq]
    have hchNe0 : BitVec.ofNat 64 ch ≠ 0#64 := fun h => by
      have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ch < 2 ^ 64)] at h1
      have h0t : (0#64 : BitVec 64).toNat = 0 := rfl; rw [h0t] at h1; omega
    let xlpBody : Nat → LeakTrace := fun i =>
      [.load i8 ((out + BitVec.ofNat 64 (16 * k)) + BitVec.ofNat 64 i),
       .load i8 (out64 + BitVec.ofNat 64 i),
       .store i8 ((out + BitVec.ofNat 64 (16 * k)) + BitVec.ofNat 64 i)]
    refine wpGen_ct_doWhile_u64 Inv (BitVec.ofNat 64 ch) (fun _ => ()) xlpBody hchNe0 hm2 ?_
      (fun _ _ hL2 => by t_ct_unfold; exact hL2) ?_
    · intro _ m3 hm3; dsimp only [Blocks.get_here]; t_ct_unfold
      have hremSub : BitVec.ofNat 64 (n - 16 * k) - BitVec.ofNat 64 ch =
          BitVec.ofNat 64 (n - 16 * k - ch) := bv64_sub_ofNat (Nat.min_le_left _ _) (by omega)
      have hmore : CmpOp.ne.evalBits (BitVec.ofNat 64 (n - 16 * k) - BitVec.ofNat 64 ch) 0#64 =
          decide (k + 1 < nChunks) := by
        rw [hremSub, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          ct_bv64_ne_const_iff (n - 16 * k - ch) 0 (by omega) (by decide)]
        by_cases hlt : k + 1 < nChunks <;> simp [hlt] <;> dsimp [ch, nChunks] at * <;> omega
      rw [hmore]; refine ⟨fun hlt => ?_, fun hdone => ?_⟩
      · have hk1 : k + 1 < nChunks := of_decide_eq_true hlt
        have hch16' : ch = 16 := by dsimp [ch, nChunks] at *; omega
        have hrem16 : n - 16 * k - ch = n - 16 * (k + 1) := by omega
        refine hL (nChunks - 1 - (k + 1)) _ m3 _ (by omega)
          ⟨k + 1, hk1, by omega,
           by rw [hch16', bv64_add_assoc_ofNat, show 16 * k + 16 = 16 * (k + 1) by omega],
           by rw [hch16', bv64_add_assoc_ofNat, show 16 * k + 16 = 16 * (k + 1) by omega],
           by rw [hremSub, hrem16], hm3, ?_⟩
        have hs := doWhileLeak_step trPre 0 k nChunks chunkBody hk1
        simp only [Nat.zero_add] at hs
        rw [htr']
        simpa only [chunkBody, xlpBody, in64, ch, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : min (n - 16 * k) 16 < 2 ^ 64),
          BitVec.ofNat_eq_ofNat, decide_eq_true hk1, List.append_assoc,
          List.cons_append, List.nil_append] using hs
      · have heq : k + 1 = nChunks := by have := of_decide_eq_false hdone; omega
        refine hB () m3 _ ⟨hm3, ?_⟩
        have hl := doWhileLeak_last trPre 0 k nChunks chunkBody heq
        simp only [Nat.zero_add] at hl
        rw [htr']
        simpa only [chunkBody, xlpBody, in64, ch, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : min (n - 16 * k) 16 < 2 ^ 64),
          BitVec.ofNat_eq_ofNat, decide_eq_false (by omega : ¬k + 1 < nChunks),
          List.append_assoc, List.cons_append, List.nil_append] using hl
    · intro _ _ i mL trL hi hmL hkX
      have hi' : i < ch := by
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ch < 2 ^ 64)] using hi
      have hmOut : (region out n ⋆ (region rk_buf (64 * (midN + 2)) ⋆
          region j0_ws144 144 ⋆ R)) mL := by dsimp only [Inv] at hmL; framecalc using hmL
      have hmJ : (region j0_ws144 144 ⋆ (region out n ⋆ region rk_buf (64 * (midN + 2)) ⋆
          R)) mL := by dsimp only [Inv] at hmL; framecalc using hmL
      obtain ⟨bi, hbi⟩ := load_region_bits (b := 1) (by decide) (off := 16 * k + i)
        (by omega) (by omega) hmOut
      obtain ⟨ki, hki⟩ := load_region_bits (b := 1) (by decide) (off := 80 + i)
        (by omega) (by decide) hmJ
      rw [← bv64_add_assoc_ofNat out (16 * k) i] at hbi
      rw [← bv64_add_assoc_ofNat j0_ws144 80 i] at hki
      dsimp only [Blocks.get_here]; t_ct_unfold
      obtain ⟨hok, hmL'⟩ := store_region_bits (b := 1) (bi ^^^ ki) (by decide) (off := 16 * k + i)
        (by omega) (by omega) hmOut
      rw [← bv64_add_assoc_ofNat out (16 * k) i] at hok
      exact ⟨bi, hbi, ki, hki, hok, hkX _ _ (by dsimp only [Inv]; framecalc using hmL')
        (by simp [xlpBody, out64, List.append_assoc])⟩

/-- Disjunctive CT soundness for `$gcm_gctr_core`: supports both disjoint and exact in-place. -/
public theorem gcmGctrCoreBssl_ct :
    ∀ args m tr Q X, gcmGctrCoreBsslCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmBsslCtEnv gcmGctrCoreFn.body args m tr Q X := by
  intro args m tr Q X h
  rcases h with hDisj | hInplace
  · exact Func.wpGen_conseq ObsSem.ct_mono aesGcmCtEnv_refines_bssl gcmGctrCoreFn_wf
      (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) (gcmGctrCore_ct_sound args m tr Q X hDisj)
  · exact gcmGctrCore_inplace_ct args m tr Q X hInplace

/-! ## 5. Stack-Parametric `ObsSem.ct` Proofs for BoringSSL Seal, Open, & In-Place Entry -/

private theorem ct_cfg_load3 (is256 : Bool) (cfg : BitVec 64)
    {nonceLen tagLen maxOutLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (aesGcmBsslCfgCt is256 cfg nonceLen tagLen maxOutLen ⋆ R) m) :
    let nlOff : BitVec 64 := if is256 then 44#64 else 28#64
    let tlOff : BitVec 64 := if is256 then 52#64 else 36#64
    let moOff : BitVec 64 := if is256 then 60#64 else 44#64
    loadVal m i64 (cfg + nlOff) = some (BitVec.ofNat 64 nonceLen) ∧
    loadVal m i64 (cfg + tlOff) = some (BitVec.ofNat 64 tagLen) ∧
    loadVal m i64 (cfg + moOff) = some (BitVec.ofNat 64 maxOutLen) := by
  dsimp only [aesGcmBsslCfgCt] at hm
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

private theorem aesGcmBsslSeal_ct_aux (is256 : Bool) :
    ∀ args m tr Q X, aesGcmBsslSealCtSpec is256 args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmBsslCtEnv (aesGcmBsslSealBody is256) args m tr Q X := by
  rintro ⟨out, cfg, aad, aad_len, pt, pt_len, ⟨⟩⟩ m tr₀ Q X
    ⟨aadLen, ptLen, tagLen, maxOutLen, R, htagLo, htagHi, hneedLe, hmoLt, haadMax, hptMax,
     rfl, rfl, hMode⟩
  have hptLt : ptLen < 2 ^ 64 := by unfold gcmMaxPtBytes at hptMax; omega
  have haadLt : aadLen < 2 ^ 64 := by unfold gcmMaxAadBytes at haadMax; omega
  have htlLt : tagLen < 2 ^ 64 := by omega
  obtain ⟨Rcfg', hmCfg'⟩ : ∃ R', (aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆ R') m := by
    rcases hMode with ⟨_, hm, _⟩ | ⟨_, hm, _⟩
    · exact ⟨_, by framecalc using hm⟩
    · exact ⟨_, by framecalc using hm⟩
  obtain ⟨l1, l2, l3⟩ := ct_cfg_load3 is256 cfg hmCfg'
  dsimp only [Func.wpGen, aesGcmBsslSealBody]; t_ct_unfold
  refine ⟨BitVec.ofNat 64 12, l1, BitVec.ofNat 64 tagLen, l2, BitVec.ofNat 64 maxOutLen, l3, ?_⟩
  let nlOff : BitVec 64 := if is256 then 44#64 else 28#64
  let tlOff : BitVec 64 := if is256 then 52#64 else 36#64
  let moOff : BitVec 64 := if is256 then 60#64 else 44#64
  let ivOff : BitVec 64 := if is256 then 32#64 else 16#64
  let rkN : Nat := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
  let midN : Nat := if is256 then 13 else 9
  let workBytes : Nat := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
  have hrkEq : 64 * (midN + 2) =
      (if is256 then aes256GcmRkBytes else aes128GcmRkBytes) := by
    cases is256 <;> rfl
  have hmidEq : (if is256 then (13#64 : BitVec 64) else 9#64) = BitVec.ofNat 64 midN := by
    cases is256 <;> rfl
  have halTrue : gcmCheckAliasB pt (BitVec.ofNat 64 ptLen) out
      (BitVec.ofNat 64 maxOutLen) = true := by
    rcases hMode with ⟨ht, _, _⟩ | ⟨rfl, _, _⟩
    · exact ht
    · exact gcmCheckAliasB_same _ _ _
  let tr1 := tr₀ ++ [.load i64 (cfg + nlOff), .load i64 (cfg + tlOff), .load i64 (cfg + moOff),
    .call "gcm_check_alias"]
  refine wpGen_ct_call_has (fun (rc, ()) m' tr' => rc = 1#64 ∧ m' = m ∧ tr' = tr1)
    (by dsimp only [vals, Arg.val]; rw [bsslCtEnv_check_alias]
        dsimp only [gcmCheckAliasCtSpec]
        rw [halTrue]
        simp only [↓reduceIte, tr1, List.append_assoc, List.cons_append, List.nil_append]
        exact ⟨trivial, trivial, rfl⟩)
    fun ⟨rc, ⟨⟩⟩ m' tr' ⟨hrc, hm', htr'⟩ => ?_
  subst hrc; subst m'; subst htr'; t_ct_unfold
  rw [show CmpOp.eq.evalBits 1#64 0#64 = false by decide]
  refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
  refine wpGen_ct_join_group (fun () _ _ => False) (fun _ () _ _ hf => False.elim hf) fun _ _ => ?_
  t_ct_unfold
  rw [show CmpOp.ne.evalBits (BitVec.ofNat 64 12) 12#64 = false by decide,
    show CmpOp.ult.evalBits (BitVec.ofNat 64 tagLen) 1#64 = false by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        ct_bv64_ult_const_iff tagLen 1 htlLt (by decide)]; exact decide_eq_false (by omega),
    show CmpOp.ugt.evalBits (BitVec.ofNat 64 tagLen) 16#64 = false by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ct_bv64_ugt_const_iff tagLen 16 htlLt (by decide)]; exact decide_eq_false (by omega),
    show CmpOp.ugt.evalBits (BitVec.ofNat 64 aadLen) (BitVec.ofNat 64 gcmMaxAadBytes) = false by
      rw [ct_bv64_ugt_const_iff aadLen gcmMaxAadBytes haadLt (by unfold gcmMaxAadBytes; decide)]
      exact decide_eq_false (by omega),
    show CmpOp.ugt.evalBits (BitVec.ofNat 64 ptLen) (BitVec.ofNat 64 gcmMaxPtBytes) = false by
      rw [ct_bv64_ugt_const_iff ptLen gcmMaxPtBytes hptLt (by unfold gcmMaxPtBytes; decide)]
      exact decide_eq_false (by omega),
    show CmpOp.ugt.evalBits (BitVec.ofNat 64 ptLen + BitVec.ofNat 64 tagLen)
        (BitVec.ofNat 64 maxOutLen) = false by
      rw [bv64_add_ofNat_nat, ct_bv64_ugt_const_iff (ptLen + tagLen) maxOutLen (by omega) hmoLt]
      exact decide_eq_false (by omega)]
  refine ⟨fun h => Bool.noConfusion h, fun _ =>
    ⟨fun h => Bool.noConfusion h, fun _ =>
      ⟨fun h => Bool.noConfusion h, fun _ =>
        ⟨fun h => Bool.noConfusion h, fun _ =>
          ⟨fun h => Bool.noConfusion h, fun _ =>
            ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩⟩⟩⟩⟩⟩
  refine ⟨⟨by cases is256 <;> decide, by decide, by cases is256 <;> decide⟩,
    fun ws bs _ hbs m_all hm_all done hdone => ?_⟩
  let rk_buf := ws + 16#64; let iv12 := cfg + ivOff
  let j0_ws := rk_buf + BitVec.ofNat 64 rkN; let tag_ws := j0_ws + 144#64
  let tag_out := out + BitVec.ofNat 64 ptLen
  have hOutSp : region out maxOutLen =
      (region out ptLen ⋆ region tag_out tagLen ⋆
        region (out + BitVec.ofNat 64 (ptLen + tagLen)) (maxOutLen - ptLen - tagLen)) := by
    have hs := region_slice out (off := ptLen) (slice := tagLen) (len := maxOutLen)
      (by omega) (by omega)
    simpa [tag_out] using hs
  rcases hMode with ⟨_, hm, hQ⟩ | ⟨rfl, hm, hQ⟩
  · -- Disjoint valid seal
    let BaseInv : Mem 64 → Prop :=
      region out maxOutLen ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
        region aad aadLen ⋆ region pt ptLen ⋆ R
    let FullInv : Mem 64 → Prop := region ws workBytes ⋆ BaseInv
    have hmFull : FullInv m_all := ct_sep_bytes_to_region hbs hm hm_all
    t_ct_unfold
    refine bssl_callExpandKeyK_ct is256 rk_buf cfg
      (by dsimp only [FullInv, BaseInv, aesGcmBsslCfgCt] at hmFull
          rw [ct_ws_region_split is256 ws] at hmFull; framecalc using hmFull) _ fun m1 hm1 => ?_
    rw [hmidEq]
    refine bssl_gcmInitWsK_ct iv12 rk_buf j0_ws tag_ws midN (by cases is256 <;> decide)
      (by cases is256 <;> decide) (by rw [hrkEq]; framecalc using hm1) _ fun m2 hm2 => ?_
    t_ct_unfold
    have hm2Full : FullInv m2 := by
      dsimp only [FullInv, BaseInv, aesGcmBsslCfgCt]
      rw [ct_ws_region_split is256 ws, ← hrkEq]; framecalc using hm2
    refine ct_call_inv FullInv (gcmGctrCoreLeak out pt ptLen rk_buf j0_ws midN)
      (Or.inl ⟨ptLen, midN, _, hptLt, by cases is256 <;> decide, by cases is256 <;> decide,
        rfl, rfl, by dsimp only [vals, Arg.val, FullInv, BaseInv] at hm2Full ⊢
                     rw [ct_ws_region_split is256 ws, hOutSp, ← hrkEq] at hm2Full
                     framecalc using hm2Full,
        fun m3 hm3 => ⟨by
          dsimp only [vals, Arg.val] at hm3
          dsimp only [FullInv, BaseInv]; rw [ct_ws_region_split is256 ws, hOutSp, ← hrkEq]
          framecalc using hm3, rfl⟩⟩)
      fun () m3 hm3 => ?_
    refine ct_call_inv FullInv (gcmTagCoreLeak ws tag_ws aad aadLen out ptLen)
      ⟨aadLen, ptLen, _, haadMax, hptMax, rfl, rfl,
        by dsimp only [vals, Arg.val, FullInv, BaseInv] at hm3 ⊢
           rw [ct_ws_region_split is256 ws, hOutSp] at hm3; framecalc using hm3,
        fun m4 hm4 => ⟨by
          dsimp only [vals, Arg.val] at hm4
          dsimp only [FullInv, BaseInv]; rw [ct_ws_region_split is256 ws, hOutSp]
          framecalc using hm4, rfl⟩⟩
      fun () m4 hm4 => ?_
    t_ct_unfold
    have hwsTagSp : region ws 16 =
      (region ws tagLen ⋆ region (ws + BitVec.ofNat 64 tagLen) (16 - tagLen)) := by
      simpa [show tagLen + (16 - tagLen) = 16 by omega] using
        region_split (a := ws) (n1 := tagLen) (n2 := 16 - tagLen) (by omega)
    have hm4Sp : ((region ws tagLen ⋆ region (ws + BitVec.ofNat 64 tagLen) (16 - tagLen)) ⋆
        region (ws + 16#64) rkN ⋆ region (ws + 16#64 + BitVec.ofNat 64 rkN) 144 ⋆
        region (ws + 16#64 + BitVec.ofNat 64 rkN + 144#64) 80 ⋆
        (region out ptLen ⋆ region tag_out tagLen ⋆
          region (out + BitVec.ofNat 64 (ptLen + tagLen)) (maxOutLen - ptLen - tagLen)) ⋆
        aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆ region aad aadLen ⋆
        region pt ptLen ⋆ R) m4 := by
      dsimp only [FullInv, BaseInv] at hm4
      rw [ct_ws_region_split is256 ws, hOutSp, hwsTagSp] at hm4; framecalc using hm4
    refine ct_call_inv FullInv (gcmCopyBytesLeak tag_out ws tagLen)
      ⟨tagLen, _, htlLt, rfl,
        by dsimp only [vals, Arg.val]; framecalc using hm4Sp,
        fun m5 hm5 => ⟨by
          dsimp only [vals, Arg.val] at hm5
          dsimp only [FullInv, BaseInv]; rw [ct_ws_region_split is256 ws, hOutSp, hwsTagSp]
          framecalc using hm5, rfl⟩⟩
      fun () m5 hm5 => ?_
    refine ct_call_inv FullInv (gcmMemzeroLeak ws workBytes)
      ⟨workBytes, _,
        by cases is256 <;> simp [workBytes, aes128GcmOpenWorkBytes, aes256GcmOpenWorkBytes],
        rfl, by dsimp only [vals, Arg.val, FullInv] at hm5 ⊢; exact hm5,
        fun m6 hm6 => ⟨by dsimp only [vals, Arg.val] at hm6; exact hm6, rfl⟩⟩
      fun () m6 hm6 => ?_
    t_ct_unfold
    dsimp only [FullInv] at hm6
    obtain ⟨m', hsep, hm'⟩ := ct_sep_region_reclaim (P := BaseInv) (sep_ac hm6)
    refine hdone (1#64, ()) m6 _ ⟨m', hsep, ?_⟩
    dsimp only [wpGen, vals, Arg.val]
    have hq := hQ 1#64 m' ws hm'
    cases is256 <;>
      simpa [aesGcmBsslSealValidLeak, tr1, nlOff, tlOff, moOff, ivOff, rkN, midN, workBytes,
        rk_buf, iv12, j0_ws, tag_ws, tag_out, List.append_assoc, List.cons_append,
        List.nil_append] using hq
  · -- Exact in-place (out = pt) valid seal
    let BaseInv : Mem 64 → Prop :=
      region out maxOutLen ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
        region aad aadLen ⋆ R
    let FullInv : Mem 64 → Prop := region ws workBytes ⋆ BaseInv
    have hmFull : FullInv m_all := ct_sep_bytes_to_region hbs hm hm_all
    t_ct_unfold
    refine bssl_callExpandKeyK_ct is256 rk_buf cfg
      (by dsimp only [FullInv, BaseInv, aesGcmBsslCfgCt] at hmFull
          rw [ct_ws_region_split is256 ws] at hmFull; framecalc using hmFull) _ fun m1 hm1 => ?_
    rw [hmidEq]
    refine bssl_gcmInitWsK_ct iv12 rk_buf j0_ws tag_ws midN (by cases is256 <;> decide)
      (by cases is256 <;> decide) (by rw [hrkEq]; framecalc using hm1) _ fun m2 hm2 => ?_
    t_ct_unfold
    have hm2Full : FullInv m2 := by
      dsimp only [FullInv, BaseInv, aesGcmBsslCfgCt]
      rw [ct_ws_region_split is256 ws, ← hrkEq]; framecalc using hm2
    refine ct_call_inv FullInv (gcmGctrCoreLeak out out ptLen rk_buf j0_ws midN)
      (Or.inr ⟨rfl, ptLen, midN, _, hptLt, by cases is256 <;> decide, by cases is256 <;> decide,
        rfl, rfl, by dsimp only [vals, Arg.val, FullInv, BaseInv] at hm2Full ⊢
                     rw [ct_ws_region_split is256 ws, hOutSp, ← hrkEq] at hm2Full
                     framecalc using hm2Full,
        fun m3 hm3 => ⟨by
          dsimp only [vals, Arg.val] at hm3
          dsimp only [FullInv, BaseInv]; rw [ct_ws_region_split is256 ws, hOutSp, ← hrkEq]
          framecalc using hm3, rfl⟩⟩)
      fun () m3 hm3 => ?_
    refine ct_call_inv FullInv (gcmTagCoreLeak ws tag_ws aad aadLen out ptLen)
      ⟨aadLen, ptLen, _, haadMax, hptMax, rfl, rfl,
        by dsimp only [vals, Arg.val, FullInv, BaseInv] at hm3 ⊢
           rw [ct_ws_region_split is256 ws, hOutSp] at hm3; framecalc using hm3,
        fun m4 hm4 => ⟨by
          dsimp only [vals, Arg.val] at hm4
          dsimp only [FullInv, BaseInv]; rw [ct_ws_region_split is256 ws, hOutSp]
          framecalc using hm4, rfl⟩⟩
      fun () m4 hm4 => ?_
    t_ct_unfold
    have hwsTagSp : region ws 16 =
      (region ws tagLen ⋆ region (ws + BitVec.ofNat 64 tagLen) (16 - tagLen)) := by
      simpa [show tagLen + (16 - tagLen) = 16 by omega] using
        region_split (a := ws) (n1 := tagLen) (n2 := 16 - tagLen) (by omega)
    have hm4Sp : ((region ws tagLen ⋆ region (ws + BitVec.ofNat 64 tagLen) (16 - tagLen)) ⋆
        region (ws + 16#64) rkN ⋆ region (ws + 16#64 + BitVec.ofNat 64 rkN) 144 ⋆
        region (ws + 16#64 + BitVec.ofNat 64 rkN + 144#64) 80 ⋆
        (region out ptLen ⋆ region tag_out tagLen ⋆
          region (out + BitVec.ofNat 64 (ptLen + tagLen)) (maxOutLen - ptLen - tagLen)) ⋆
        aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆ region aad aadLen ⋆ R) m4 := by
      dsimp only [FullInv, BaseInv] at hm4
      rw [ct_ws_region_split is256 ws, hOutSp, hwsTagSp] at hm4; framecalc using hm4
    refine ct_call_inv FullInv (gcmCopyBytesLeak tag_out ws tagLen)
      ⟨tagLen, _, htlLt, rfl,
        by dsimp only [vals, Arg.val]; framecalc using hm4Sp,
        fun m5 hm5 => ⟨by
          dsimp only [vals, Arg.val] at hm5
          dsimp only [FullInv, BaseInv]; rw [ct_ws_region_split is256 ws, hOutSp, hwsTagSp]
          framecalc using hm5, rfl⟩⟩
      fun () m5 hm5 => ?_
    refine ct_call_inv FullInv (gcmMemzeroLeak ws workBytes)
      ⟨workBytes, _,
        by cases is256 <;> simp [workBytes, aes128GcmOpenWorkBytes, aes256GcmOpenWorkBytes],
        rfl, by dsimp only [vals, Arg.val, FullInv] at hm5 ⊢; exact hm5,
        fun m6 hm6 => ⟨by dsimp only [vals, Arg.val] at hm6; exact hm6, rfl⟩⟩
      fun () m6 hm6 => ?_
    t_ct_unfold
    dsimp only [FullInv] at hm6
    obtain ⟨m', hsep, hm'⟩ := ct_sep_region_reclaim (P := BaseInv) (sep_ac hm6)
    refine hdone (1#64, ()) m6 _ ⟨m', hsep, ?_⟩
    dsimp only [wpGen, vals, Arg.val]
    have hq := hQ 1#64 m' ws hm'
    cases is256 <;>
      simpa [aesGcmBsslSealValidLeak, tr1, nlOff, tlOff, moOff, ivOff, rkN, midN, workBytes,
        rk_buf, iv12, j0_ws, tag_ws, tag_out, List.append_assoc, List.cons_append,
        List.nil_append] using hq

public theorem aes128GcmBsslSeal_ct :
    ∀ args m tr Q X, aesGcmBsslSealCtSpec false args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmBsslCtEnv aes128GcmBsslSealFn.body args m tr Q X :=
  aesGcmBsslSeal_ct_aux false

public theorem aes256GcmBsslSeal_ct :
    ∀ args m tr Q X, aesGcmBsslSealCtSpec true args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmBsslCtEnv aes256GcmBsslSealFn.body args m tr Q X :=
  aesGcmBsslSeal_ct_aux true

private theorem aesGcmBsslOpen_ct_aux (is256 : Bool) :
    ∀ args m tr Q X, aesGcmBsslOpenCtSpec is256 args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmBsslCtEnv (aesGcmBsslOpenBody is256) args m tr Q X := by
  rintro ⟨out, cfg, aad, aad_len, ct_tag, ct_tag_len, ⟨⟩⟩ m tr₀ Q X
    ⟨aadLen, ctLen, tagLen, maxOutLen, R, htagLo, htagHi, hctLeMo, hmoLt, haadMax, hctMax,
     rfl, rfl, hMode⟩
  have hctLt : ctLen < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
  have hctTagLt : ctLen + tagLen < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
  have haadLt : aadLen < 2 ^ 64 := by unfold gcmMaxAadBytes at haadMax; omega
  have htlLt : tagLen < 2 ^ 64 := by omega
  obtain ⟨Rcfg', hmCfg'⟩ : ∃ R', (aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆ R') m := by
    rcases hMode with ⟨_, hm, _⟩ | ⟨_, _, _, _, _, hm, _⟩
    · exact ⟨_, by framecalc using hm⟩
    · exact ⟨_, by framecalc using hm⟩
  obtain ⟨l1, l2, l3⟩ := ct_cfg_load3 is256 cfg hmCfg'
  dsimp only [Func.wpGen, aesGcmBsslOpenBody]; t_ct_unfold
  refine ⟨BitVec.ofNat 64 12, l1, BitVec.ofNat 64 tagLen, l2, BitVec.ofNat 64 maxOutLen, l3, ?_⟩
  let nlOff : BitVec 64 := if is256 then 44#64 else 28#64
  let tlOff : BitVec 64 := if is256 then 52#64 else 36#64
  let moOff : BitVec 64 := if is256 then 60#64 else 44#64
  let ivOff : BitVec 64 := if is256 then 32#64 else 16#64
  let rkN : Nat := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
  let midN : Nat := if is256 then 13 else 9
  let workBytes : Nat := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
  have hrkEq : 64 * (midN + 2) =
      (if is256 then aes256GcmRkBytes else aes128GcmRkBytes) := by
    cases is256 <;> rfl
  have hmidEq : (if is256 then (13#64 : BitVec 64) else 9#64) = BitVec.ofNat 64 midN := by
    cases is256 <;> rfl
  have halTrue : gcmCheckAliasB ct_tag (BitVec.ofNat 64 (ctLen + tagLen)) out
      (BitVec.ofNat 64 maxOutLen) = true := by
    rcases hMode with ⟨ht, _, _⟩ | ⟨rfl, _, _, _, _, _, _⟩
    · exact ht
    · exact gcmCheckAliasB_same _ _ _
  let tr1 := tr₀ ++ [.load i64 (cfg + nlOff), .load i64 (cfg + tlOff), .load i64 (cfg + moOff),
    .call "gcm_check_alias"]
  refine wpGen_ct_call_has (fun (rc, ()) m' tr' => rc = 1#64 ∧ m' = m ∧ tr' = tr1)
    (by dsimp only [vals, Arg.val]; rw [bsslCtEnv_check_alias]
        dsimp only [gcmCheckAliasCtSpec]
        rw [halTrue]
        simp only [↓reduceIte, tr1, List.append_assoc, List.cons_append, List.nil_append]
        exact ⟨trivial, trivial, rfl⟩)
    fun ⟨rc, ⟨⟩⟩ m' tr' ⟨hrc, hm', htr'⟩ => ?_
  subst hrc; subst m'; subst htr'; t_ct_unfold
  rw [show CmpOp.eq.evalBits 1#64 0#64 = false by decide]
  refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
  refine wpGen_ct_join_group (fun () _ _ => False) (fun _ () _ _ hf => False.elim hf) fun _ _ => ?_
  t_ct_unfold
  have hsub : BitVec.ofNat 64 (ctLen + tagLen) - BitVec.ofNat 64 tagLen =
      BitVec.ofNat 64 ctLen := by
    rw [← bv64_add_ofNat_nat, BitVec.add_sub_cancel]
  rw [show CmpOp.ne.evalBits (BitVec.ofNat 64 12) 12#64 = false by decide,
    show CmpOp.ult.evalBits (BitVec.ofNat 64 tagLen) 1#64 = false by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        ct_bv64_ult_const_iff tagLen 1 htlLt (by decide)]; exact decide_eq_false (by omega),
    show CmpOp.ugt.evalBits (BitVec.ofNat 64 tagLen) 16#64 = false by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ct_bv64_ugt_const_iff tagLen 16 htlLt (by decide)]; exact decide_eq_false (by omega),
    show CmpOp.ult.evalBits (BitVec.ofNat 64 (ctLen + tagLen)) (BitVec.ofNat 64 tagLen) = false by
      rw [ct_bv64_ult_const_iff (ctLen + tagLen) tagLen hctTagLt htlLt]
      exact decide_eq_false (by omega)]
  refine ⟨fun h => Bool.noConfusion h, fun _ =>
    ⟨fun h => Bool.noConfusion h, fun _ =>
      ⟨fun h => Bool.noConfusion h, fun _ =>
        ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩⟩⟩⟩
  rw [hsub,
    show CmpOp.ugt.evalBits (BitVec.ofNat 64 aadLen) (BitVec.ofNat 64 gcmMaxAadBytes) = false by
      rw [ct_bv64_ugt_const_iff aadLen gcmMaxAadBytes haadLt (by unfold gcmMaxAadBytes; decide)]
      exact decide_eq_false (by omega),
    show CmpOp.ugt.evalBits (BitVec.ofNat 64 ctLen) (BitVec.ofNat 64 gcmMaxPtBytes) = false by
      rw [ct_bv64_ugt_const_iff ctLen gcmMaxPtBytes hctLt (by unfold gcmMaxPtBytes; decide)]
      exact decide_eq_false (by omega),
    show CmpOp.ugt.evalBits (BitVec.ofNat 64 ctLen) (BitVec.ofNat 64 maxOutLen) = false by
      rw [ct_bv64_ugt_const_iff ctLen maxOutLen hctLt hmoLt]
      exact decide_eq_false (by omega)]
  refine ⟨fun h => Bool.noConfusion h, fun _ =>
    ⟨fun h => Bool.noConfusion h, fun _ =>
      ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩⟩⟩
  refine ⟨⟨by cases is256 <;> decide, by decide, by cases is256 <;> decide⟩,
    fun ws bs _ hbs m_all hm_all done hdone => ?_⟩
  let tag_in := ct_tag + BitVec.ofNat 64 ctLen
  let rk_buf := ws + 16#64; let iv12 := cfg + ivOff
  let j0_ws := rk_buf + BitVec.ofNat 64 rkN; let tag_ws := j0_ws + 144#64
  have hwsTagSp : region ws 16 =
      (region ws tagLen ⋆ region (ws + BitVec.ofNat 64 tagLen) (16 - tagLen)) := by
    simpa [show tagLen + (16 - tagLen) = 16 by omega] using
      region_split (a := ws) (n1 := tagLen) (n2 := 16 - tagLen) (by omega)
  rcases hMode with ⟨_, hm, hQ⟩ | ⟨rfl, totalLen, hctTagLeTot, hmoLeTot, htotLe64, hm, hQ⟩
  · -- Disjoint valid open
    let BaseInv : Mem 64 → Prop :=
      region out maxOutLen ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
        region aad aadLen ⋆ region ct_tag (ctLen + tagLen) ⋆ R
    let FullInv : Mem 64 → Prop := region ws workBytes ⋆ BaseInv
    have hOutSp : region out maxOutLen =
        (region out ctLen ⋆ region (out + BitVec.ofNat 64 ctLen) (maxOutLen - ctLen)) := by
      simpa [show ctLen + (maxOutLen - ctLen) = maxOutLen by omega] using
        region_split (a := out) (n1 := ctLen) (n2 := maxOutLen - ctLen) (by omega)
    have hCtSp : region ct_tag (ctLen + tagLen) = (region ct_tag ctLen ⋆ region tag_in tagLen) :=
      region_split (by omega)
    have hmFull : FullInv m_all := ct_sep_bytes_to_region hbs hm hm_all
    t_ct_unfold
    refine bssl_callExpandKeyK_ct is256 rk_buf cfg
      (by dsimp only [FullInv, BaseInv, aesGcmBsslCfgCt] at hmFull
          rw [ct_ws_region_split is256 ws] at hmFull; framecalc using hmFull) _ fun m1 hm1 => ?_
    rw [hmidEq]
    refine bssl_gcmInitWsK_ct iv12 rk_buf j0_ws tag_ws midN (by cases is256 <;> decide)
      (by cases is256 <;> decide) (by rw [hrkEq]; framecalc using hm1) _ fun m2 hm2 => ?_
    have hm2Full : FullInv m2 := by
      dsimp only [FullInv, BaseInv, aesGcmBsslCfgCt]
      rw [ct_ws_region_split is256 ws, ← hrkEq]; framecalc using hm2
    refine ct_call_inv FullInv (gcmTagCoreLeak ws tag_ws aad aadLen ct_tag ctLen)
      ⟨aadLen, ctLen, _, haadMax, hctMax, rfl, rfl,
        by dsimp only [vals, Arg.val, FullInv, BaseInv] at hm2Full ⊢
           rw [ct_ws_region_split is256 ws, hCtSp] at hm2Full; framecalc using hm2Full,
        fun m3 hm3 => ⟨by
          dsimp only [vals, Arg.val] at hm3
          dsimp only [FullInv, BaseInv]; rw [ct_ws_region_split is256 ws, hCtSp]
          framecalc using hm3, rfl⟩⟩
      fun () m3 hm3 => ?_
    refine ct_call_inv FullInv (gcmCtEqNLeak tag_in ws tagLen)
      ⟨tagLen, _, htlLt, rfl,
        by dsimp only [vals, Arg.val, FullInv, BaseInv] at hm3 ⊢
           rw [ct_ws_region_split is256 ws, hwsTagSp, hCtSp] at hm3; framecalc using hm3,
        fun _ m4 hm4 => ⟨by
          dsimp only [vals, Arg.val] at hm4
          dsimp only [FullInv, BaseInv]; rw [ct_ws_region_split is256 ws, hwsTagSp, hCtSp]
          framecalc using hm4, rfl⟩⟩
      fun ⟨ok, ⟨⟩⟩ m4 hm4 => ?_
    t_ct_unfold
    have hm4Sp : (region ws 16 ⋆ region (ws + 16#64) (64 * (midN + 2)) ⋆
        region (ws + 16#64 + BitVec.ofNat 64 rkN) 144 ⋆
        region (ws + 16#64 + BitVec.ofNat 64 rkN + 144#64) 80 ⋆
        (region out ctLen ⋆ region (out + BitVec.ofNat 64 ctLen) (maxOutLen - ctLen)) ⋆
        aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆ region aad aadLen ⋆
        (region ct_tag ctLen ⋆ region tag_in tagLen) ⋆ R) m4 := by
      dsimp only [FullInv, BaseInv] at hm4
      rw [ct_ws_region_split is256 ws, hOutSp, hCtSp, ← hrkEq] at hm4; framecalc using hm4
    refine ct_call_inv FullInv (gcmGctrCoreLeak out ct_tag ctLen rk_buf j0_ws midN)
      (Or.inl ⟨ctLen, midN, _, hctLt, by cases is256 <;> decide, by cases is256 <;> decide,
        rfl, rfl, by dsimp only [vals, Arg.val]; framecalc using hm4Sp,
        fun m5 hm5 => ⟨by
          dsimp only [vals, Arg.val] at hm5
          dsimp only [FullInv, BaseInv]; rw [ct_ws_region_split is256 ws, hOutSp, hCtSp, ← hrkEq]
          framecalc using hm5, rfl⟩⟩)
      fun () m5 hm5 => ?_
    t_ct_unfold
    refine ct_call_inv FullInv (gcmCtMaskBytesLeak out maxOutLen)
      ⟨maxOutLen, _, hmoLt, rfl,
        by dsimp only [vals, Arg.val, FullInv, BaseInv] at hm5 ⊢; framecalc using hm5,
        fun m6 hm6 => ⟨by
          dsimp only [vals, Arg.val] at hm6
          dsimp only [FullInv, BaseInv]; framecalc using hm6, rfl⟩⟩
      fun () m6 hm6 => ?_
    refine ct_call_inv FullInv (gcmMemzeroLeak ws workBytes)
      ⟨workBytes, _,
        by cases is256 <;> simp [workBytes, aes128GcmOpenWorkBytes, aes256GcmOpenWorkBytes],
        rfl, by dsimp only [vals, Arg.val, FullInv] at hm6 ⊢; exact hm6,
        fun m7 hm7 => ⟨by dsimp only [vals, Arg.val] at hm7; exact hm7, rfl⟩⟩
      fun () m7 hm7 => ?_
    t_ct_unfold
    dsimp only [FullInv] at hm7
    obtain ⟨m', hsep, hm'⟩ := ct_sep_region_reclaim (P := BaseInv) (sep_ac hm7)
    refine hdone (ok, ()) m7 _ ⟨m', hsep, ?_⟩
    dsimp only [wpGen, vals, Arg.val]
    have hq := hQ ok m' ws hm'
    cases is256 <;>
      simpa [aesGcmBsslOpenValidLeak, tr1, nlOff, tlOff, moOff, ivOff, rkN, midN, workBytes,
        tag_in, rk_buf, iv12, j0_ws, tag_ws, List.append_assoc, List.cons_append,
        List.nil_append] using hq
  · -- Exact in-place (out = ct_tag) valid open
    let BaseInv : Mem 64 → Prop :=
      region out totalLen ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
        region aad aadLen ⋆ R
    let FullInv : Mem 64 → Prop := region ws workBytes ⋆ BaseInv
    have hTotSpCt : region out totalLen =
        (region out ctLen ⋆ region tag_in tagLen ⋆
          region (out + BitVec.ofNat 64 (ctLen + tagLen)) (totalLen - ctLen - tagLen)) := by
      have hs := region_slice out (off := ctLen) (slice := tagLen) (len := totalLen)
        hctTagLeTot htotLe64
      simpa [tag_in] using hs
    have hTotSpMo : region out totalLen =
        (region out maxOutLen ⋆
          region (out + BitVec.ofNat 64 maxOutLen) (totalLen - maxOutLen)) := by
      simpa [show maxOutLen + (totalLen - maxOutLen) = totalLen by omega] using
        region_split (a := out) (n1 := maxOutLen) (n2 := totalLen - maxOutLen) (by omega)
    have hmFull : FullInv m_all := ct_sep_bytes_to_region hbs hm hm_all
    t_ct_unfold
    refine bssl_callExpandKeyK_ct is256 rk_buf cfg
      (by dsimp only [FullInv, BaseInv, aesGcmBsslCfgCt] at hmFull
          rw [ct_ws_region_split is256 ws] at hmFull; framecalc using hmFull) _ fun m1 hm1 => ?_
    rw [hmidEq]
    refine bssl_gcmInitWsK_ct iv12 rk_buf j0_ws tag_ws midN (by cases is256 <;> decide)
      (by cases is256 <;> decide) (by rw [hrkEq]; framecalc using hm1) _ fun m2 hm2 => ?_
    have hm2Full : FullInv m2 := by
      dsimp only [FullInv, BaseInv, aesGcmBsslCfgCt]
      rw [ct_ws_region_split is256 ws, ← hrkEq]; framecalc using hm2
    refine ct_call_inv FullInv (gcmTagCoreLeak ws tag_ws aad aadLen out ctLen)
      ⟨aadLen, ctLen, _, haadMax, hctMax, rfl, rfl,
        by dsimp only [vals, Arg.val, FullInv, BaseInv] at hm2Full ⊢
           rw [ct_ws_region_split is256 ws, hTotSpCt] at hm2Full; framecalc using hm2Full,
        fun m3 hm3 => ⟨by
          dsimp only [vals, Arg.val] at hm3
          dsimp only [FullInv, BaseInv]; rw [ct_ws_region_split is256 ws, hTotSpCt]
          framecalc using hm3, rfl⟩⟩
      fun () m3 hm3 => ?_
    refine ct_call_inv FullInv (gcmCtEqNLeak tag_in ws tagLen)
      ⟨tagLen, _, htlLt, rfl,
        by dsimp only [vals, Arg.val, FullInv, BaseInv] at hm3 ⊢
           rw [ct_ws_region_split is256 ws, hwsTagSp, hTotSpCt] at hm3; framecalc using hm3,
        fun _ m4 hm4 => ⟨by
          dsimp only [vals, Arg.val] at hm4
          dsimp only [FullInv, BaseInv]; rw [ct_ws_region_split is256 ws, hwsTagSp, hTotSpCt]
          framecalc using hm4, rfl⟩⟩
      fun ⟨ok, ⟨⟩⟩ m4 hm4 => ?_
    t_ct_unfold
    have hm4Sp : (region ws 16 ⋆ region (ws + 16#64) (64 * (midN + 2)) ⋆
        region (ws + 16#64 + BitVec.ofNat 64 rkN) 144 ⋆
        region (ws + 16#64 + BitVec.ofNat 64 rkN + 144#64) 80 ⋆
        (region out ctLen ⋆ region tag_in tagLen ⋆
          region (out + BitVec.ofNat 64 (ctLen + tagLen)) (totalLen - ctLen - tagLen)) ⋆
        aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆ region aad aadLen ⋆ R) m4 := by
      dsimp only [FullInv, BaseInv] at hm4
      rw [ct_ws_region_split is256 ws, hTotSpCt, ← hrkEq] at hm4; framecalc using hm4
    refine ct_call_inv FullInv (gcmGctrCoreLeak out out ctLen rk_buf j0_ws midN)
      (Or.inr ⟨rfl, ctLen, midN, _, hctLt, by cases is256 <;> decide, by cases is256 <;> decide,
        rfl, rfl, by dsimp only [vals, Arg.val]; framecalc using hm4Sp,
        fun m5 hm5 => ⟨by
          dsimp only [vals, Arg.val] at hm5
          dsimp only [FullInv, BaseInv]; rw [ct_ws_region_split is256 ws, hTotSpCt, ← hrkEq]
          framecalc using hm5, rfl⟩⟩)
      fun () m5 hm5 => ?_
    t_ct_unfold
    refine ct_call_inv FullInv (gcmCtMaskBytesLeak out maxOutLen)
      ⟨maxOutLen, _, hmoLt, rfl,
        by dsimp only [vals, Arg.val, FullInv, BaseInv] at hm5 ⊢
           rw [hTotSpMo] at hm5; framecalc using hm5,
        fun m6 hm6 => ⟨by
          dsimp only [vals, Arg.val] at hm6
          dsimp only [FullInv, BaseInv]; rw [hTotSpMo]; framecalc using hm6, rfl⟩⟩
      fun () m6 hm6 => ?_
    refine ct_call_inv FullInv (gcmMemzeroLeak ws workBytes)
      ⟨workBytes, _,
        by cases is256 <;> simp [workBytes, aes128GcmOpenWorkBytes, aes256GcmOpenWorkBytes],
        rfl, by dsimp only [vals, Arg.val, FullInv] at hm6 ⊢; exact hm6,
        fun m7 hm7 => ⟨by dsimp only [vals, Arg.val] at hm7; exact hm7, rfl⟩⟩
      fun () m7 hm7 => ?_
    t_ct_unfold
    dsimp only [FullInv] at hm7
    obtain ⟨m', hsep, hm'⟩ := ct_sep_region_reclaim (P := BaseInv) (sep_ac hm7)
    refine hdone (ok, ()) m7 _ ⟨m', hsep, ?_⟩
    dsimp only [wpGen, vals, Arg.val]
    have hq := hQ ok m' ws hm'
    cases is256 <;>
      simpa [aesGcmBsslOpenValidLeak, tr1, nlOff, tlOff, moOff, ivOff, rkN, midN, workBytes,
        tag_in, rk_buf, iv12, j0_ws, tag_ws, List.append_assoc, List.cons_append,
        List.nil_append] using hq

public theorem aes128GcmBsslOpen_ct :
    ∀ args m tr Q X, aesGcmBsslOpenCtSpec false args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmBsslCtEnv aes128GcmBsslOpenFn.body args m tr Q X :=
  aesGcmBsslOpen_ct_aux false

public theorem aes256GcmBsslOpen_ct :
    ∀ args m tr Q X, aesGcmBsslOpenCtSpec true args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmBsslCtEnv aes256GcmBsslOpenFn.body args m tr Q X :=
  aesGcmBsslOpen_ct_aux true

private theorem aesGcmInplaceOpenEntry_ct_aux (is256 : Bool) :
    ∀ args m tr Q X, aesGcmInplaceOpenEntryCtSpec is256 args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmBsslCtEnv (aesGcmInplaceOpenEntryBody is256) args m tr Q X := by
  rintro ⟨buf, cfg, aad, aad_len, src_ct_tag, ct_tag_len, ⟨⟩⟩ m tr₀ Q X
    ⟨aadLen, ctLen, tagLen, maxOutLen, R, htagLo, htagHi, hctLeMo, hmoLeTot,
     haadMax, hctMax, rfl, rfl, hm, hQ⟩
  have hctTagLt : ctLen + tagLen < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
  let Inv := fun m' : Mem 64 =>
    (region buf (ctLen + tagLen) ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
      region aad aadLen ⋆ region src_ct_tag (ctLen + tagLen) ⋆ R) m'
  dsimp only [Func.wpGen, aesGcmInplaceOpenEntryBody]
  refine ct_call_inv Inv (gcmCopyBytesLeak buf src_ct_tag (ctLen + tagLen))
    ⟨ctLen + tagLen, _, hctTagLt, rfl,
      by dsimp only [vals, Arg.val]; framecalc using hm,
      fun m1 hm1 => ⟨by
        dsimp only [vals, Arg.val] at hm1; dsimp only [Inv]; framecalc using hm1, rfl⟩⟩
    fun () m1 hm1 => ?_
  cases is256
  · refine wpGen_ct_call_has Q
      ⟨aadLen, ctLen, tagLen, maxOutLen, region src_ct_tag (ctLen + tagLen) ⋆ R,
       htagLo, htagHi, hctLeMo, by omega, haadMax, hctMax, rfl, rfl,
       Or.inr ⟨rfl, ctLen + tagLen, Nat.le_refl _, hmoLeTot, by omega,
         by dsimp only [vals, Arg.val, Inv] at hm1 ⊢; framecalc using hm1,
         fun rc m2 ws hm2 => by
           dsimp only [vals, Arg.val] at hm2
           simpa [aesGcmInplaceOpenEntryLeak, List.append_assoc, List.cons_append,
             List.nil_append] using hQ rc m2 ws (by framecalc using hm2)⟩⟩
      fun ⟨rc, ⟨⟩⟩ m2 tr2 h => h
  · refine wpGen_ct_call_has Q
      ⟨aadLen, ctLen, tagLen, maxOutLen, region src_ct_tag (ctLen + tagLen) ⋆ R,
       htagLo, htagHi, hctLeMo, by omega, haadMax, hctMax, rfl, rfl,
       Or.inr ⟨rfl, ctLen + tagLen, Nat.le_refl _, hmoLeTot, by omega,
         by dsimp only [vals, Arg.val, Inv] at hm1 ⊢; framecalc using hm1,
         fun rc m2 ws hm2 => by
           dsimp only [vals, Arg.val] at hm2
           simpa [aesGcmInplaceOpenEntryLeak, List.append_assoc, List.cons_append,
             List.nil_append] using hQ rc m2 ws (by framecalc using hm2)⟩⟩
      fun ⟨rc, ⟨⟩⟩ m2 tr2 h => h

public theorem aes128GcmInplaceOpenEntry_ct :
    ∀ args m tr Q X, aesGcmInplaceOpenEntryCtSpec false args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmBsslCtEnv aes128GcmInplaceOpenEntryFn.body args m tr Q X :=
  aesGcmInplaceOpenEntry_ct_aux false

public theorem aes256GcmInplaceOpenEntry_ct :
    ∀ args m tr Q X, aesGcmInplaceOpenEntryCtSpec true args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmBsslCtEnv aes256GcmInplaceOpenEntryFn.body args m tr Q X :=
  aesGcmInplaceOpenEntry_ct_aux true

/-! ## 6. Closed `ModuleOkG ObsSem.ct` Across All 29 Functions (`aesGcmBsslMod_ct_ok`) -/

private theorem aesGcmBase_ct_lift {fn : Fn} (hmem : fn ∈ aesGcmFns)
    (hagree : ∀ xs m tr Q X, aesGcmBsslCtEnv.call fn.name fn.as fn.rs xs m tr Q X →
      aesGcmCtEnv.call fn.name fn.as fn.rs xs m tr Q X) :
    ∀ xs m tr Q X, aesGcmBsslCtEnv.call fn.name fn.as fn.rs xs m tr Q X →
      Func.wpGen ObsSem.ct aesGcmBsslCtEnv fn.body xs m tr Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hmem
  have ⟨hwf, _, hct⟩ := aesGcmMod_ct_ok.fnsOk pre fn post hsplit
  intro xs m tr Q X hc
  exact Func.wpGen_conseq ObsSem.ct_mono aesGcmCtEnv_refines_bssl hwf
    (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) (hct xs m tr Q X (hagree xs m tr Q X hc))

/-- Complete `ModuleOkG ObsSem.ct aesGcmBsslCtEnv aesGcmBsslMod` certificate covering ALL `29/29`
functions in `aesGcmBsslMod` with exact microarchitectural leakage traces (`0` stubs). -/
public theorem aesGcmBsslMod_ct_ok :
    ModuleOkG ObsSem.ct aesGcmBsslCtEnv aesGcmBsslMod :=
  moduleOkG_of_checkAcyclic aesGcmBsslMod_checkAcyclic
    (fun fn hmem => by
      dsimp only [aesGcmBsslMod, aesGcmBsslFns] at hmem
      rw [List.mem_append] at hmem
      rcases hmem with hBase | hNew
      · obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hBase
        exact (aesGcmMod_ct_ok.fnsOk pre fn post hsplit).1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hNew
        rcases hNew with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
          | exact gcmCheckAliasFn_wf | exact gcmCtEqNFn_wf | exact gcmCopyBytesFn_wf
          | exact aes128GcmBsslSealFn_wf | exact aes128GcmBsslOpenFn_wf
          | exact aes256GcmBsslSealFn_wf | exact aes256GcmBsslOpenFn_wf
          | exact aes128GcmInplaceOpenEntryFn_wf | exact aes256GcmInplaceOpenEntryFn_wf)
    (fun fn hmem => by
      dsimp only [aesGcmBsslMod, aesGcmBsslFns] at hmem
      rw [List.mem_append] at hmem
      rcases hmem with hBase | hNew
      · by_cases hgc : fn = gcmGctrCoreFn
        · subst hgc; exact gcmGctrCoreBssl_ct
        · refine aesGcmBase_ct_lift hBase fun xs m tr Q X h => ?_
          dsimp only [aesGcmFns] at hBase
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hBase
          rcases hBase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact h | exact absurd rfl hgc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hNew
        rcases hNew with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact gcmCheckAlias_ct aesGcmBsslCtEnv
        · exact gcmCtEqN_ct aesGcmBsslCtEnv
        · exact gcmCopyBytes_ct aesGcmBsslCtEnv
        · exact aes128GcmBsslSeal_ct
        · exact aes128GcmBsslOpen_ct
        · exact aes256GcmBsslSeal_ct
        · exact aes256GcmBsslOpen_ct
        · exact aes128GcmInplaceOpenEntry_ct
        · exact aes256GcmInplaceOpenEntry_ct)

end LeanQbe.T.Examples.Crypto.AesGcm
