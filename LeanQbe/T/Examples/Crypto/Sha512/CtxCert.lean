/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha512.CtxProofsCt
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Certificate & `#assert_std3` Guards for 208B `SHA512_CTX` (`Sha512.CtxCert`)

Zero `Amd64` / `Arm64` imports, `<= std3`, `0` sorry:
1. Portable `sha512CtxUnit : QbeUnit` (`18` functions + `640`B `.rodata` `K512[80]`).
2. `Func.IsCT`, 2-run `ct_noninterference`, and non-vacuity witnesses for `OPENSSL_cleanse`,
   `SHA512_Init`, `SHA384_Init`, `sha512_ctx_store_be_n`, `SHA512_Update`, `SHA512_Final`,
   `SHA384_Final`, and BoringSSL 6-arg `HKDF_extract_sha512`.
3. `#assert_std3` kernel environment guards across `Ctx`, `CtxProofs`, `CtxProofsCt`, and `CtxCert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha512.Ctx

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Sha512
open LeanQbe.T.Examples.Crypto.Sha512.Spec

/-- Verified QBE unit containing all 18 `SHA512_CTX` / `HKDF_extract_sha512` functions and
`.rodata` `K512[80]`. -/
@[expose] public def sha512CtxUnit : QbeUnit :=
  ⟨sha512CtxMod, sha512CtxEnv, sha512CtxMod_ok⟩

public theorem opensslCleanse_isCT :
    Func.IsCT sha512CtxCtEnv opensslCleanseFn.body
      (fun (p : BitVec 64 × BitVec 64) _ => (p.1, p.2, ()))
      (fun _ m => m)
      (fun p m => ∃ R, (region p.1 p.2.toNat ⋆ R) m)
      (fun p => opensslCleanseLeak p.1 p.2) := by
  intro p m tr₀ ⟨R, hm⟩
  exact opensslCleanse_ct _ m tr₀ _ _ ⟨R, hm, fun _ _ => rfl⟩

public theorem sha512CtxInit_isCT :
    Func.IsCT sha512CtxCtEnv sha512CtxInitFn.body
      (fun (sha : BitVec 64) _ => (sha, ()))
      (fun _ m => m)
      (fun sha m => ∃ R, (region sha 208 ⋆ R) m)
      sha512CtxInitLeak := by
  intro sha m tr₀ ⟨R, hm⟩
  exact sha512CtxInit_ct _ m tr₀ _ _ ⟨R, hm, fun _ _ => rfl⟩

public theorem hkdfExtractSha512Ctx_isCT :
    Func.IsCT sha512CtxCtEnv hkdfExtractSha512CtxFn.body
      (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, ()))
      (fun _ m => m)
      (fun p m => if p.2.2.2.2.2.toNat < maxMsgBytes ∧ p.2.2.2.1.toNat < maxMsgBytes then
        ∃ R, (region p.1 1216 ⋆ (if p.2.1 = 0#64 then emp else region p.2.1 8) ⋆
          region p.2.2.1 p.2.2.2.1.toNat ⋆ region p.2.2.2.2.1 p.2.2.2.2.2.toNat ⋆ R) m else True)
      (fun p => hkdfExtractSha512CtxLeak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  intro p m tr₀ hval
  apply hkdfExtractSha512Ctx_ct _ m tr₀
  dsimp only [hkdfExtractSha512CtxCtSpec] at hval ⊢
  split
  · next hok => simp only [hok] at hval; rcases hval with ⟨R, hm⟩
                exact ⟨R, hm, fun _ _ => rfl⟩
  · exact rfl

public theorem hkdfExtractSha512Ctx_noninterference
    {outKey outLen secret seclen salt slen : BitVec 64} {m₁ m₂ : Mem 64}
    (h1 : if slen.toNat < maxMsgBytes ∧ seclen.toNat < maxMsgBytes then
      ∃ R, (region outKey 1216 ⋆ (if outLen = 0#64 then emp else region outLen 8) ⋆
        region secret seclen.toNat ⋆ region salt slen.toNat ⋆ R) m₁ else True)
    (h2 : if slen.toNat < maxMsgBytes ∧ seclen.toNat < maxMsgBytes then
      ∃ R, (region outKey 1216 ⋆ (if outLen = 0#64 then emp else region outLen 8) ⋆
        region secret seclen.toNat ⋆ region salt slen.toNat ⋆ R) m₂ else True) :
    ∃ L, Func.wpGen ObsSem.ct sha512CtxCtEnv hkdfExtractSha512CtxFn.body
          (outKey, outLen, secret, seclen, salt, slen, ()) m₁ [] (fun _ _ tr => tr = L)
          (fun _ _ _ _ _ => False) ∧
        Func.wpGen ObsSem.ct sha512CtxCtEnv hkdfExtractSha512CtxFn.body
          (outKey, outLen, secret, seclen, salt, slen, ()) m₂ [] (fun _ _ tr => tr = L)
          (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference hkdfExtractSha512Ctx_isCT
    (pub := (outKey, outLen, secret, seclen, salt, slen)) h1 h2

public theorem sha512CtxStoreBeN_noninterference
    {out st nw : BitVec 64} {m₁ m₂ : Mem 64}
    (h1 : nw.toNat ≤ 8 ∧ ∃ R, (region out (8 * nw.toNat) ⋆ region st 64 ⋆ R) m₁)
    (h2 : nw.toNat ≤ 8 ∧ ∃ R, (region out (8 * nw.toNat) ⋆ region st 64 ⋆ R) m₂) :
    ∃ L, Func.wpGen ObsSem.ct sha512CtxCtEnv sha512CtxStoreBeNFn.body
          (out, st, nw, ()) m₁ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
        Func.wpGen ObsSem.ct sha512CtxCtEnv sha512CtxStoreBeNFn.body
          (out, st, nw, ()) m₂ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference sha512CtxStoreBeN_isCT (pub := (out, st, nw)) h1 h2

public theorem sha512CtxUpdate208_noninterference
    {c data len kptr wptr : BitVec 64} {num md : BitVec 16} {hi : BitVec 32} {lo : BitVec 64}
    {m₁ m₂ : Mem 64}
    (h1 : sha512CtxUpdate208CtValid (c, data, len, kptr, wptr, num, md, hi, lo) m₁)
    (h2 : sha512CtxUpdate208CtValid (c, data, len, kptr, wptr, num, md, hi, lo) m₂) :
    ∃ L, Func.wpGen ObsSem.ct sha512CtxCtEnv sha512CtxUpdate208Fn.body
          (c, data, len, kptr, wptr, ()) m₁ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
        Func.wpGen ObsSem.ct sha512CtxCtEnv sha512CtxUpdate208Fn.body
          (c, data, len, kptr, wptr, ()) m₂ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference sha512CtxUpdate208_isCT
    (pub := (c, data, len, kptr, wptr, num, md, hi, lo)) h1 h2

public theorem sha512CtxFinal208_noninterference
    {out sha kptr wptr : BitVec 64} {num md : BitVec 16} {hi : BitVec 32} {lo : BitVec 64}
    {m₁ m₂ : Mem 64}
    (h1 : sha512CtxFinal208CtValid (out, sha, kptr, wptr, num, md, hi, lo) m₁)
    (h2 : sha512CtxFinal208CtValid (out, sha, kptr, wptr, num, md, hi, lo) m₂) :
    ∃ L, Func.wpGen ObsSem.ct sha512CtxCtEnv sha512CtxFinal208Fn.body
          (out, sha, kptr, wptr, ()) m₁ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
        Func.wpGen ObsSem.ct sha512CtxCtEnv sha512CtxFinal208Fn.body
          (out, sha, kptr, wptr, ()) m₂ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference sha512CtxFinal208_isCT
    (pub := (out, sha, kptr, wptr, num, md, hi, lo)) h1 h2

public theorem sha384CtxFinal208_noninterference
    {out sha kptr wptr : BitVec 64} {num md : BitVec 16} {hi : BitVec 32} {lo : BitVec 64}
    {m₁ m₂ : Mem 64}
    (h1 : sha384CtxFinal208CtValid (out, sha, kptr, wptr, num, md, hi, lo) m₁)
    (h2 : sha384CtxFinal208CtValid (out, sha, kptr, wptr, num, md, hi, lo) m₂) :
    ∃ L, Func.wpGen ObsSem.ct sha512CtxCtEnv sha384CtxFinal208Fn.body
          (out, sha, kptr, wptr, ()) m₁ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
        Func.wpGen ObsSem.ct sha512CtxCtEnv sha384CtxFinal208Fn.body
          (out, sha, kptr, wptr, ()) m₂ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference sha384CtxFinal208_isCT
    (pub := (out, sha, kptr, wptr, num, md, hi, lo)) h1 h2

#assert_std3 sha512Ctx_sizeof_eq
#assert_std3 k512RodataDef_alignOk
#assert_std3 k512RodataDef_length
#assert_std3 k512RodataVals_eq_K512
#assert_std3 sha512CtxMod_rodataWf
#assert_std3 sha512CtxMod_rodataPic
#assert_std3 sha512CtxMod_ok
#assert_std3 sha512CtxMod_doitSafe
#assert_std3 sha512CtxMod_ct_ok
#assert_std3 sha512CtxUnit
#assert_std3 opensslCleanse_isCT
#assert_std3 sha512CtxInit_isCT
#assert_std3 hkdfExtractSha512Ctx_isCT
#assert_std3 hkdfExtractSha512Ctx_noninterference
#assert_std3 sha512CtxStoreBeN_ct
#assert_std3 sha512CtxStoreBeN_isCT
#assert_std3 sha512CtxStoreBeN_noninterference
#assert_std3 sha512CtxStoreBeNCtSpec_nonvacuous
#assert_std3 sha512CtxUpdate208_ct
#assert_std3 sha512CtxUpdate208_isCT
#assert_std3 sha512CtxUpdate208_noninterference
#assert_std3 sha512CtxUpdate208CtSpec_nonvacuous
#assert_std3 sha512CtxFinal208_ct
#assert_std3 sha512CtxFinal208_isCT
#assert_std3 sha512CtxFinal208_noninterference
#assert_std3 sha512CtxFinal208CtSpec_nonvacuous
#assert_std3 sha384CtxFinal208_ct
#assert_std3 sha384CtxFinal208_isCT
#assert_std3 sha384CtxFinal208_noninterference
#assert_std3 sha384CtxFinal208CtSpec_nonvacuous

end LeanQbe.T.Examples.Crypto.Sha512.Ctx
