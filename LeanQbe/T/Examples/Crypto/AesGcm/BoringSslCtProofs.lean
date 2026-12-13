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
meta import LeanQbe.T.Logic.FrameCalc.Tactic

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
open LeanQbe.T.Examples.Crypto.CtKit (ModuleOkG moduleOkG_of_checkAcyclic ctEnvEntry ct_call_inv)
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

private theorem ct_ws_region_split (is256 : Bool) (ws : BitVec 64) :
    let rkN := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
    let workBytes := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
    region ws workBytes =
      (region ws 16 ⋆ region (ws + 16#64) rkN ⋆
        region (ws + 16#64 + BitVec.ofNat 64 rkN) 144 ⋆
        region (ws + 16#64 + BitVec.ofNat 64 rkN + 144#64) 80) :=
  (aesGcmOpen_ws_merge is256 ws).symm

/-! ## 3. Helper Function CT Proofs, `Func.IsCT`, & Noninterference -/

/-- CT soundness of `$gcm_check_alias` (0 branches, 0 memory accesses). -/
private theorem gcmCheckAlias_ct (Γ : WpEnvG LeakTrace) :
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
    simpa [beq_iff_eq] using gcm_checkAlias_eq_ite in_p in_len out_p out_len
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
private theorem gcmCtEqN_ct (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, gcmCtEqNCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct Γ gcmCtEqNFn.body args m tr Q X := by
  rintro ⟨pa, pb, n, ⟨⟩⟩ m tr₀ Q X ⟨len, R, hlenLt, rfl, hm, hQ⟩
  let Inv := fun m' : Mem 64 => (region pa len ⋆ region pb len ⋆ R) m'
  dsimp only [Func.wpGen, gcmCtEqNFn, gcmCtEqNBody]; t_ct_unfold
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
    bv64_eq_const_iff len 0 hlenLt (by decide)]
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
      (by dsimp only [Inv] at hm'; fperm hm' : (region pa len ⋆ (region pb len ⋆ R)) m')
    obtain ⟨vb, hvb⟩ := load_region_bits (b := 1) (by decide) (off := k) (by omega) (by omega)
      (by dsimp only [Inv] at hm'; fperm hm' : (region pb len ⋆ (region pa len ⋆ R)) m')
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
private theorem gcmCopyBytes_ct (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, gcmCopyBytesCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct Γ gcmCopyBytesFn.body args m tr Q X := by
  rintro ⟨dst, src, len, ⟨⟩⟩ m tr₀ Q X ⟨n, R, hnLt, rfl, hm, hQ⟩
  let Inv := fun m' : Mem 64 => (region dst n ⋆ region src n ⋆ R) m'
  dsimp only [Func.wpGen, gcmCopyBytesFn, gcmCopyBytesBody]; t_ct_unfold
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
    bv64_eq_const_iff n 0 hnLt (by decide)]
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
        (by dsimp only [Inv] at hmL; fperm hmL : (region src n ⋆ (region dst n ⋆ R)) mL)
      obtain ⟨hok, hmL'⟩ := store_region_bits (b := 1) b (by decide) (off := i)
        (by omega) (by omega)
        (by dsimp only [Inv] at hmL; fperm hmL : (region dst n ⋆ (region src n ⋆ R)) mL)
      dsimp only [Blocks.get_here]; t_ct_unfold
      exact ⟨b, hb, hok, hkX _ _ (by dsimp only [Inv]; fperm hmL')
        (by simp [body, List.append_assoc])⟩

/-! ## 4. In-Place `$gcm_gctr_core` CT Proof & Disjunctive `gcmGctrCoreBssl_ct` -/

/-- Exact in-place (`out = inp`) CT soundness for `$gcm_gctr_core`. -/
private theorem gcmGctrCore_inplace_ct :
    ∀ args m tr Q X, gcmGctrCoreInplaceCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmBsslCtEnv gcmGctrCoreFn.body args m tr Q X := by
  rintro ⟨out, inp, len, rk_buf, j0_ws144, mid_rounds, ⟨⟩⟩ m tr₀ Q X
    ⟨rfl, n, midN, R, hnLt, hge1, hle32, rfl, rfl, hm, hQ⟩
  exact gcmGctrCore_ct_gen aesGcmCtEnv_refines_bssl out out rk_buf j0_ws144 n midN R
    hnLt hge1 hle32
    (fun hmL _ hoff => load_region_bits (b := 1) (by decide) hoff (by omega)
      (by fperm hmL : (region out n ⋆ (R ⋆ region rk_buf (64 * (midN + 2)) ⋆
        region j0_ws144 144)) _))
    (by fperm hm) (fun m' hm' => hQ m' (by fperm hm'))

/-- Disjunctive CT soundness for `$gcm_gctr_core`: supports both disjoint and exact in-place. -/
private theorem gcmGctrCoreBssl_ct :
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
    (by fperm hm : (word8Array (cfg + (if is256 then 44#64 else 28#64))
      [BitVec.ofNat 64 nonceLen] ⋆ _) m)
  have l2 := load_word8Array (i := 0) (by simp)
    (by fperm hm : (word8Array (cfg + (if is256 then 52#64 else 36#64))
      [BitVec.ofNat 64 tagLen] ⋆ _) m)
  have l3 := load_word8Array (i := 0) (by simp)
    (by fperm hm : (word8Array (cfg + (if is256 then 60#64 else 44#64))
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
    · exact ⟨_, by fperm hm⟩
    · exact ⟨_, by fperm hm⟩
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
        bv64_ult_const_iff tagLen 1 htlLt (by decide)]; exact decide_eq_false (by omega),
    show CmpOp.ugt.evalBits (BitVec.ofNat 64 tagLen) 16#64 = false by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        bv64_ofNat_ugt_const_iff tagLen 16 htlLt (by decide)]; exact decide_eq_false (by omega),
    show CmpOp.ugt.evalBits (BitVec.ofNat 64 aadLen) (BitVec.ofNat 64 gcmMaxAadBytes) = false by
      rw [bv64_ofNat_ugt_const_iff aadLen gcmMaxAadBytes haadLt (by unfold gcmMaxAadBytes; decide)]
      exact decide_eq_false (by omega),
    show CmpOp.ugt.evalBits (BitVec.ofNat 64 ptLen) (BitVec.ofNat 64 gcmMaxPtBytes) = false by
      rw [bv64_ofNat_ugt_const_iff ptLen gcmMaxPtBytes hptLt (by unfold gcmMaxPtBytes; decide)]
      exact decide_eq_false (by omega),
    show CmpOp.ugt.evalBits (BitVec.ofNat 64 ptLen + BitVec.ofNat 64 tagLen)
        (BitVec.ofNat 64 maxOutLen) = false by
      rw [bv64_add_ofNat_nat,
        bv64_ofNat_ugt_const_iff (ptLen + tagLen) maxOutLen (by omega) hmoLt]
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
    simpa [tag_out] using region_slice out (off := ptLen) (slice := tagLen) (len := maxOutLen)
      (by omega) (by omega)
  obtain ⟨Rpt, hm, hGctrStep, hQ⟩ :
      ∃ Rpt : Mem 64 → Prop,
        let BaseInv := region out maxOutLen ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
          region aad aadLen ⋆ Rpt
        let FullInv := region ws workBytes ⋆ BaseInv
        BaseInv m ∧
        (∀ m2 tr2, FullInv m2 →
          gcmGctrCoreBsslCtSpec
            (out, pt, BitVec.ofNat 64 ptLen, rk_buf, j0_ws, BitVec.ofNat 64 midN, ())
            m2 tr2
            (fun _ m3 tr3 => FullInv m3 ∧
              tr3 = tr2 ++ gcmGctrCoreLeak out pt ptLen rk_buf j0_ws midN)
            (fun _ _ _ _ _ => False)) ∧
        (∀ (rc : BitVec 64) m' (ws' : BitVec 64), BaseInv m' →
          Q (rc, ()) m'
            (tr₀ ++ aesGcmBsslSealValidLeak is256 out cfg aad aadLen pt ptLen tagLen ws')) := by
    let Fseal : Mem 64 → Prop :=
      region ws 16 ⋆ region tag_ws 80 ⋆ region tag_out tagLen ⋆
        region (out + BitVec.ofNat 64 (ptLen + tagLen)) (maxOutLen - ptLen - tagLen) ⋆
        aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆ region aad aadLen ⋆ R
    rcases hMode with ⟨_, hm, hQ⟩ | ⟨rfl, hm, hQ⟩
    · refine ⟨region pt ptLen ⋆ R, by fperm hm, fun m2 tr2 hm2 => Or.inl ⟨ptLen, midN, Fseal,
        hptLt, by cases is256 <;> decide, by cases is256 <;> decide, rfl, rfl, ?_,
        fun m3 hm3 => ⟨?_, rfl⟩⟩, fun rc m' ws' hm' => hQ rc m' ws' (by fperm hm')⟩
      · dsimp only [Fseal]; rw [ct_ws_region_split is256 ws, hOutSp] at hm2
        rw [hrkEq]; fperm hm2
      · dsimp only [Fseal] at hm3; rw [hrkEq] at hm3
        rw [ct_ws_region_split is256 ws, hOutSp]; fperm hm3
    · refine ⟨R, hm, fun m2 tr2 hm2 => Or.inr ⟨rfl, ptLen, midN, Fseal, hptLt,
        by cases is256 <;> decide, by cases is256 <;> decide, rfl, rfl, ?_,
        fun m3 hm3 => ⟨?_, rfl⟩⟩, hQ⟩
      · dsimp only [Fseal]; rw [ct_ws_region_split is256 ws, hOutSp] at hm2
        rw [hrkEq]; fperm hm2
      · dsimp only [Fseal] at hm3; rw [hrkEq] at hm3
        rw [ct_ws_region_split is256 ws, hOutSp]; fperm hm3
  let BaseInv : Mem 64 → Prop :=
    region out maxOutLen ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
      region aad aadLen ⋆ Rpt
  let FullInv : Mem 64 → Prop := region ws workBytes ⋆ BaseInv
  have hmFull : FullInv m_all := sep_bytes_to_region hbs hm hm_all
  t_ct_unfold
  refine callExpandKeyK_ct aesGcmCtEnv_refines_bssl is256 rk_buf cfg
    (by dsimp only [FullInv, BaseInv, aesGcmBsslCfgCt] at hmFull
        rw [ct_ws_region_split is256 ws] at hmFull; fperm hmFull) _ fun m1 hm1 => ?_
  rw [hmidEq]
  refine gcmInitWsK_ct aesGcmCtEnv_refines_bssl iv12 rk_buf j0_ws tag_ws midN
    (by cases is256 <;> decide) (by cases is256 <;> decide)
    (by rw [hrkEq]; fperm hm1) _ fun m2 hm2 => ?_
  t_ct_unfold
  have hm2Full : FullInv m2 := by
    dsimp only [FullInv, BaseInv, aesGcmBsslCfgCt]
    rw [hrkEq] at hm2; rw [ct_ws_region_split is256 ws]; fperm hm2
  refine ct_call_inv FullInv (gcmGctrCoreLeak out pt ptLen rk_buf j0_ws midN)
    (by dsimp only [vals, Arg.val]; exact hGctrStep m2 _ hm2Full)
    fun () m3 hm3 => ?_
  refine ct_call_inv FullInv (gcmTagCoreLeak ws tag_ws aad aadLen out ptLen)
    ⟨aadLen, ptLen, _, haadMax, hptMax, rfl, rfl,
      by dsimp only [vals, Arg.val, FullInv, BaseInv] at hm3 ⊢
         rw [ct_ws_region_split is256 ws, hOutSp] at hm3; fperm hm3,
      fun m4 hm4 => ⟨by
        dsimp only [vals, Arg.val] at hm4
        dsimp only [FullInv, BaseInv]; rw [ct_ws_region_split is256 ws, hOutSp]
        fperm hm4, rfl⟩⟩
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
      aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆ region aad aadLen ⋆ Rpt) m4 := by
    dsimp only [FullInv, BaseInv] at hm4
    rw [ct_ws_region_split is256 ws, hOutSp, hwsTagSp] at hm4; fperm hm4
  refine ct_call_inv FullInv (gcmCopyBytesLeak tag_out ws tagLen)
    ⟨tagLen, _, htlLt, rfl,
      by dsimp only [vals, Arg.val]; fperm hm4Sp,
      fun m5 hm5 => ⟨by
        dsimp only [vals, Arg.val] at hm5
        dsimp only [FullInv, BaseInv]; rw [ct_ws_region_split is256 ws, hOutSp, hwsTagSp]
        fperm hm5, rfl⟩⟩
    fun () m5 hm5 => ?_
  refine ct_call_inv FullInv (gcmMemzeroLeak ws workBytes)
    ⟨workBytes, _,
      by cases is256 <;> simp [workBytes, aes128GcmOpenWorkBytes, aes256GcmOpenWorkBytes],
      rfl, by dsimp only [vals, Arg.val, FullInv] at hm5 ⊢; exact hm5,
      fun m6 hm6 => ⟨by dsimp only [vals, Arg.val] at hm6; exact hm6, rfl⟩⟩
    fun () m6 hm6 => ?_
  t_ct_unfold
  dsimp only [FullInv] at hm6
  obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim (P := BaseInv) (by fperm hm6)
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
    · exact ⟨_, by fperm hm⟩
    · exact ⟨_, by fperm hm⟩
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
        bv64_ult_const_iff tagLen 1 htlLt (by decide)]; exact decide_eq_false (by omega),
    show CmpOp.ugt.evalBits (BitVec.ofNat 64 tagLen) 16#64 = false by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        bv64_ofNat_ugt_const_iff tagLen 16 htlLt (by decide)]; exact decide_eq_false (by omega),
    show CmpOp.ult.evalBits (BitVec.ofNat 64 (ctLen + tagLen)) (BitVec.ofNat 64 tagLen) = false by
      rw [bv64_ult_const_iff (ctLen + tagLen) tagLen hctTagLt htlLt]
      exact decide_eq_false (by omega)]
  refine ⟨fun h => Bool.noConfusion h, fun _ =>
    ⟨fun h => Bool.noConfusion h, fun _ =>
      ⟨fun h => Bool.noConfusion h, fun _ =>
        ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩⟩⟩⟩
  rw [hsub,
    show CmpOp.ugt.evalBits (BitVec.ofNat 64 aadLen) (BitVec.ofNat 64 gcmMaxAadBytes) = false by
      rw [bv64_ofNat_ugt_const_iff aadLen gcmMaxAadBytes haadLt (by unfold gcmMaxAadBytes; decide)]
      exact decide_eq_false (by omega),
    show CmpOp.ugt.evalBits (BitVec.ofNat 64 ctLen) (BitVec.ofNat 64 gcmMaxPtBytes) = false by
      rw [bv64_ofNat_ugt_const_iff ctLen gcmMaxPtBytes hctLt (by unfold gcmMaxPtBytes; decide)]
      exact decide_eq_false (by omega),
    show CmpOp.ugt.evalBits (BitVec.ofNat 64 ctLen) (BitVec.ofNat 64 maxOutLen) = false by
      rw [bv64_ofNat_ugt_const_iff ctLen maxOutLen hctLt hmoLt]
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
  obtain ⟨outTot, Rpt, Rtag, ReqN, hmoLeTot, htotLe64, hm, hTagIn, hEqNIn, hGctrStep, hQ⟩ :
      ∃ (outTot : Nat) (Rpt Rtag ReqN : Mem 64 → Prop),
        let BaseInv := region out outTot ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆
          region aad aadLen ⋆ Rpt
        let FullInv := region ws workBytes ⋆ BaseInv
        maxOutLen ≤ outTot ∧ outTot ≤ 2 ^ 64 ∧ BaseInv m ∧
        (∀ m2, FullInv m2 → (region ws 16 ⋆ region tag_ws 80 ⋆ region aad aadLen ⋆
          region ct_tag ctLen ⋆ Rtag) m2 ∧
          ∀ m3, (region ws 16 ⋆ region tag_ws 80 ⋆ region aad aadLen ⋆
            region ct_tag ctLen ⋆ Rtag) m3 → FullInv m3) ∧
        (∀ m3, FullInv m3 → (region tag_in tagLen ⋆ region ws tagLen ⋆ ReqN) m3 ∧
          ∀ m4, (region tag_in tagLen ⋆ region ws tagLen ⋆ ReqN) m4 → FullInv m4) ∧
        (∀ m4 tr4, FullInv m4 →
          gcmGctrCoreBsslCtSpec
            (out, ct_tag, BitVec.ofNat 64 ctLen, rk_buf, j0_ws, BitVec.ofNat 64 midN, ())
            m4 tr4
            (fun _ m5 tr5 => FullInv m5 ∧
              tr5 = tr4 ++ gcmGctrCoreLeak out ct_tag ctLen rk_buf j0_ws midN)
            (fun _ _ _ _ _ => False)) ∧
        (∀ (rc : BitVec 64) m' (ws' : BitVec 64), BaseInv m' →
          Q (rc, ()) m'
            (tr₀ ++ aesGcmBsslOpenValidLeak is256 out cfg aad aadLen ct_tag ctLen tagLen
              maxOutLen ws')) := by
    let FwsRest := region rk_buf rkN ⋆ region j0_ws 144 ⋆
      aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆ R
    rcases hMode with ⟨_, hm, hQ⟩ | ⟨rfl, totalLen, hctTagLeTot, hmoLeTot, htotLe64, hm, hQ⟩
    · have hOutSp : region out maxOutLen =
          (region out ctLen ⋆ region (out + BitVec.ofNat 64 ctLen) (maxOutLen - ctLen)) := by
        simpa [show ctLen + (maxOutLen - ctLen) = maxOutLen by omega] using
          region_split (a := out) (n1 := ctLen) (n2 := maxOutLen - ctLen) (by omega)
      have hCtSp : region ct_tag (ctLen + tagLen) = (region ct_tag ctLen ⋆ region tag_in tagLen) :=
        region_split (by omega)
      let Fgctr := region ws 16 ⋆ region tag_ws 80 ⋆
        region (out + BitVec.ofNat 64 ctLen) (maxOutLen - ctLen) ⋆
        aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆ region aad aadLen ⋆
        region tag_in tagLen ⋆ R
      refine ⟨maxOutLen, region ct_tag (ctLen + tagLen) ⋆ R,
        region out maxOutLen ⋆ region tag_in tagLen ⋆ FwsRest,
        region (ws + BitVec.ofNat 64 tagLen) (16 - tagLen) ⋆ region tag_ws 80 ⋆
          region out maxOutLen ⋆ region aad aadLen ⋆ region ct_tag ctLen ⋆ FwsRest,
        Nat.le_refl _, by omega, by fperm hm,
        fun m2 hm2 => ⟨by dsimp only [FwsRest]; rw [ct_ws_region_split is256 ws, hCtSp] at hm2
                          fperm hm2,
          fun m3 hm3 => by dsimp only [FwsRest] at hm3; rw [ct_ws_region_split is256 ws, hCtSp]
                           fperm hm3⟩,
        fun m3 hm3 =>
          ⟨by dsimp only [FwsRest]; rw [ct_ws_region_split is256 ws, hwsTagSp, hCtSp] at hm3
              fperm hm3,
          fun m4 hm4 => by dsimp only [FwsRest] at hm4
                           rw [ct_ws_region_split is256 ws, hwsTagSp, hCtSp]; fperm hm4⟩,
        fun m4 tr4 hm4 => Or.inl ⟨ctLen, midN, Fgctr, hctLt, by cases is256 <;> decide,
          by cases is256 <;> decide, rfl, rfl,
          by dsimp only [Fgctr]; rw [ct_ws_region_split is256 ws, hOutSp, hCtSp] at hm4
             rw [hrkEq]; fperm hm4,
          fun m5 hm5 => ⟨by dsimp only [Fgctr] at hm5; rw [hrkEq] at hm5
                            rw [ct_ws_region_split is256 ws, hOutSp, hCtSp]
                            fperm hm5, rfl⟩⟩,
        fun rc m' ws' hm' => hQ rc m' ws' (by fperm hm')⟩
    · have hTotSpCt : region out totalLen =
          (region out ctLen ⋆ region tag_in tagLen ⋆
            region (out + BitVec.ofNat 64 (ctLen + tagLen)) (totalLen - ctLen - tagLen)) := by
        simpa [tag_in] using region_slice out (off := ctLen) (slice := tagLen) (len := totalLen)
          hctTagLeTot htotLe64
      let Ftail := region (out + BitVec.ofNat 64 (ctLen + tagLen)) (totalLen - ctLen - tagLen)
      let Fgctr := region ws 16 ⋆ region tag_ws 80 ⋆ region tag_in tagLen ⋆ Ftail ⋆
        aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆ region aad aadLen ⋆ R
      refine ⟨totalLen, R,
        region tag_in tagLen ⋆ Ftail ⋆ FwsRest,
        region (ws + BitVec.ofNat 64 tagLen) (16 - tagLen) ⋆ region tag_ws 80 ⋆
          region out ctLen ⋆ Ftail ⋆ region aad aadLen ⋆ FwsRest,
        hmoLeTot, htotLe64, hm,
        fun m2 hm2 => ⟨by dsimp only [Ftail, FwsRest]
                          rw [ct_ws_region_split is256 ws, hTotSpCt] at hm2; fperm hm2,
          fun m3 hm3 => by dsimp only [Ftail, FwsRest] at hm3
                           rw [ct_ws_region_split is256 ws, hTotSpCt]; fperm hm3⟩,
        fun m3 hm3 =>
          ⟨by dsimp only [Ftail, FwsRest]
              rw [ct_ws_region_split is256 ws, hwsTagSp, hTotSpCt] at hm3; fperm hm3,
          fun m4 hm4 => by dsimp only [Ftail, FwsRest] at hm4
                           rw [ct_ws_region_split is256 ws, hwsTagSp, hTotSpCt]; fperm hm4⟩,
        fun m4 tr4 hm4 => Or.inr ⟨rfl, ctLen, midN, Fgctr, hctLt, by cases is256 <;> decide,
          by cases is256 <;> decide, rfl, rfl,
          by dsimp only [Fgctr, Ftail]; rw [ct_ws_region_split is256 ws, hTotSpCt] at hm4
             rw [hrkEq]; fperm hm4,
          fun m5 hm5 => ⟨by dsimp only [Fgctr, Ftail] at hm5; rw [hrkEq] at hm5
                            rw [ct_ws_region_split is256 ws, hTotSpCt]; fperm hm5, rfl⟩⟩,
        hQ⟩
  let BaseInv : Mem 64 → Prop :=
    region out outTot ⋆ aesGcmBsslCfgCt is256 cfg 12 tagLen maxOutLen ⋆ region aad aadLen ⋆ Rpt
  let FullInv : Mem 64 → Prop := region ws workBytes ⋆ BaseInv
  have hTotSpMo : region out outTot =
      (region out maxOutLen ⋆ region (out + BitVec.ofNat 64 maxOutLen) (outTot - maxOutLen)) := by
    simpa [show maxOutLen + (outTot - maxOutLen) = outTot by omega] using
      region_split (a := out) (n1 := maxOutLen) (n2 := outTot - maxOutLen) (by omega)
  have hmFull : FullInv m_all := sep_bytes_to_region hbs hm hm_all
  t_ct_unfold
  refine callExpandKeyK_ct aesGcmCtEnv_refines_bssl is256 rk_buf cfg
    (by dsimp only [FullInv, BaseInv, aesGcmBsslCfgCt] at hmFull
        rw [ct_ws_region_split is256 ws] at hmFull; fperm hmFull) _ fun m1 hm1 => ?_
  rw [hmidEq]
  refine gcmInitWsK_ct aesGcmCtEnv_refines_bssl iv12 rk_buf j0_ws tag_ws midN
    (by cases is256 <;> decide) (by cases is256 <;> decide)
    (by rw [hrkEq]; fperm hm1) _ fun m2 hm2 => ?_
  have hm2Full : FullInv m2 := by
    dsimp only [FullInv, BaseInv, aesGcmBsslCfgCt]
    rw [hrkEq] at hm2; rw [ct_ws_region_split is256 ws]; fperm hm2
  obtain ⟨hm2Tag, hTagBack⟩ := hTagIn m2 hm2Full
  refine ct_call_inv FullInv (gcmTagCoreLeak ws tag_ws aad aadLen ct_tag ctLen)
    ⟨aadLen, ctLen, Rtag, haadMax, hctMax, rfl, rfl,
      by dsimp only [vals, Arg.val]; exact hm2Tag,
      fun m3 hm3 => ⟨hTagBack m3 (by dsimp only [vals, Arg.val] at hm3; exact hm3), rfl⟩⟩
    fun () m3 hm3 => ?_
  obtain ⟨hm3EqN, hEqNBack⟩ := hEqNIn m3 hm3
  refine ct_call_inv FullInv (gcmCtEqNLeak tag_in ws tagLen)
    ⟨tagLen, ReqN, htlLt, rfl,
      by dsimp only [vals, Arg.val]; exact hm3EqN,
      fun _ m4 hm4 => ⟨hEqNBack m4 (by dsimp only [vals, Arg.val] at hm4; exact hm4), rfl⟩⟩
    fun ⟨ok, ⟨⟩⟩ m4 hm4 => ?_
  t_ct_unfold
  refine ct_call_inv FullInv (gcmGctrCoreLeak out ct_tag ctLen rk_buf j0_ws midN)
    (by dsimp only [vals, Arg.val]; exact hGctrStep m4 _ hm4)
    fun () m5 hm5 => ?_
  t_ct_unfold
  refine ct_call_inv FullInv (gcmCtMaskBytesLeak out maxOutLen)
    ⟨maxOutLen, _, hmoLt, rfl,
      by dsimp only [vals, Arg.val, FullInv, BaseInv] at hm5 ⊢
         rw [hTotSpMo] at hm5; fperm hm5,
      fun m6 hm6 => ⟨by
        dsimp only [vals, Arg.val] at hm6
        dsimp only [FullInv, BaseInv]; rw [hTotSpMo]; fperm hm6, rfl⟩⟩
    fun () m6 hm6 => ?_
  refine ct_call_inv FullInv (gcmMemzeroLeak ws workBytes)
    ⟨workBytes, _,
      by cases is256 <;> simp [workBytes, aes128GcmOpenWorkBytes, aes256GcmOpenWorkBytes],
      rfl, by dsimp only [vals, Arg.val, FullInv] at hm6 ⊢; exact hm6,
      fun m7 hm7 => ⟨by dsimp only [vals, Arg.val] at hm7; exact hm7, rfl⟩⟩
    fun () m7 hm7 => ?_
  t_ct_unfold
  dsimp only [FullInv] at hm7
  obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim (P := BaseInv) (by fperm hm7)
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
      by dsimp only [vals, Arg.val]; fperm hm,
      fun m1 hm1 => ⟨by
        dsimp only [vals, Arg.val] at hm1; dsimp only [Inv]; fperm hm1, rfl⟩⟩
    fun () m1 hm1 => ?_
  cases is256
  · refine wpGen_ct_call_has Q
      ⟨aadLen, ctLen, tagLen, maxOutLen, region src_ct_tag (ctLen + tagLen) ⋆ R,
       htagLo, htagHi, hctLeMo, by omega, haadMax, hctMax, rfl, rfl,
       Or.inr ⟨rfl, ctLen + tagLen, Nat.le_refl _, hmoLeTot, by omega,
         by dsimp only [vals, Arg.val, Inv] at hm1 ⊢; fperm hm1,
         fun rc m2 ws hm2 => by
           dsimp only [vals, Arg.val] at hm2
           simpa [aesGcmInplaceOpenEntryLeak, List.append_assoc, List.cons_append,
             List.nil_append] using hQ rc m2 ws (by fperm hm2)⟩⟩
      fun ⟨rc, ⟨⟩⟩ m2 tr2 h => h
  · refine wpGen_ct_call_has Q
      ⟨aadLen, ctLen, tagLen, maxOutLen, region src_ct_tag (ctLen + tagLen) ⋆ R,
       htagLo, htagHi, hctLeMo, by omega, haadMax, hctMax, rfl, rfl,
       Or.inr ⟨rfl, ctLen + tagLen, Nat.le_refl _, hmoLeTot, by omega,
         by dsimp only [vals, Arg.val, Inv] at hm1 ⊢; fperm hm1,
         fun rc m2 ws hm2 => by
           dsimp only [vals, Arg.val] at hm2
           simpa [aesGcmInplaceOpenEntryLeak, List.append_assoc, List.cons_append,
             List.nil_append] using hQ rc m2 ws (by fperm hm2)⟩⟩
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
