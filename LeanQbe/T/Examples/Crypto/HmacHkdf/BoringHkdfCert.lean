/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.HmacHkdf.BoringHkdfProofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

/-!
# Arch-Free `QbeUnit`, `NativeProc`s, & `#assert_std3` Bundle (`BoringHkdfCert`)

Packages `bsslHmacHkdfUnit : QbeUnit` (`0` ISA imports, `<= std3`) with verified `NativeProc`s:
- `hkdfExtractBsslProc`: BoringSSL `(secret, salt)` order (`HMAC(key = salt, msg = secret)`).
- `hkdfExpandBsslProc`: BoringSSL `HKDF_expand` accepting **all** `0 ≤ prk_len` (including short
  `prk_len < 32`), verified with `hkdfExpandBsslDom_short_prk` and non-commutativity witnesses.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.HmacHkdf

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt LeanQbe.T.Native

/-! ## 1. Portable `QbeUnit` & Exports -/

@[expose] public def bsslHmacHkdfUnit : QbeUnit :=
  ⟨bsslHmacHkdfMod, bsslHmacHkdfEnv, bsslHmacHkdfMod_ok⟩

@[expose] public def bsslHmacHkdfExports : List Sym :=
  ["sha256_hash", "hmac_sha256", "hmac_sha256_verify",
   "hkdf_extract_sha256_bssl", "hkdf_extract_sha256_bssl_outlen", "hkdf_expand_sha256_bssl"]

/-! ## 2. BoringSSL `HKDF_extract` & `HKDF_expand` ABIs, Domains, & `QbeCallSpec`s -/

/-- Postcondition for BoringSSL-order `hkdf_extract_sha256_bssl`:
`ins[0]! = secret`, `ins[1]! = salt`,
`outs[0]! = hkdfExtractBssl secret salt = hmacSha256 salt secret`. -/
@[expose] public def hkdfExtractBsslPost : NativePost :=
  hmacLike32Post hkdfExtractBssl

public theorem hkdfExtractBssl_callSpec :
    QbeCallSpec bsslHmacHkdfUnit "hkdf_extract_sha256_bssl"
      hmacSha256Abi hmacSha256Dom hkdfExtractBsslPost :=
  hmacLike32_callSpec_of bsslHmacHkdfUnit "hkdf_extract_sha256_bssl" hkdfExtractBsslBody
    hkdfExtractBssl hkdfExtractBssl_length
    (by simp [bsslHmacHkdfUnit, bsslHmacHkdfMod, bsslHmacHkdfFns, hkdfExtractBsslFn])
    (fun hsec hsalt hsecOk hsaltOk hm hQ =>
      hkdfExtractBssl_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) _ _ _ _
        (by dsimp only [hkdfExtractBsslSpec]; rw [ite_eq_left ⟨hsaltOk, hsecOk⟩]
            exact ⟨_, _, _, hsec, hsalt, hm, hQ⟩))

/-- BoringSSL `HKDF_expand` domain: **no `32 ≤ ins[0]!.length` guard**, admitting all
`0 ≤ prk_len` up to the arena budget (matching `crypto/fipsmodule/hkdf/hkdf.cc.inc:62-114`). -/
@[expose] public def hkdfExpandBsslDom (okmLen : Nat) : NativeDom :=
  (hkdfExpandAbi okmLen).guardDom fun ins =>
    decide ((ins.toList.map List.length).sum +
      (hkdfExpandAbi okmLen).scratch.toList.sum ≤ maxNativeArenaBytes ∧
      okmLen ≤ hkdfMaxOkmBytes)

public theorem hkdfExpandBsslDom_short_prk {okmLen : Nat} {prk info : List UInt8}
    (hokm : okmLen ≤ hkdfMaxOkmBytes)
    (hfit : prk.length + info.length + (okmLen + hkdfExpandWorkBytes) ≤ maxNativeArenaBytes) :
    hkdfExpandBsslDom okmLen #[prk, info] = true := by
  simp only [hkdfExpandBsslDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, hkdfExpandAbi,
      NativeAbi.ofArgs], ?_, hokm⟩
  simpa [hkdfExpandAbi, NativeAbi.ofArgs, Nat.add_assoc] using hfit

public theorem hkdfExpandBssl_callSpec (okmLen : Nat) :
    QbeCallSpec bsslHmacHkdfUnit "hkdf_expand_sha256_bssl" (hkdfExpandAbi okmLen)
      (hkdfExpandBsslDom okmLen) (hkdfExpandPost okmLen) :=
  hkdfExpand_callSpec_of bsslHmacHkdfUnit "hkdf_expand_sha256_bssl" okmLen
    (hkdfExpandBsslDom okmLen) hkdfExpandBsslBody (fun _ => True)
    (by simp [bsslHmacHkdfUnit, bsslHmacHkdfMod, bsslHmacHkdfFns, hkdfExpandBsslFn,
          nativeSig, hkdfExpandAbi, NativeAbi.ofArgs])
    (fun ins hdom => by
      have hwf := NativeAbi.wellFormed_of_guardDom hdom
      have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
      exact ⟨hwf, by simpa [hkdfExpandAbi, NativeAbi.ofArgs] using hex.1, hex.2, trivial⟩)
    (fun hokmMax _ hbvL hbv0 hbv1 hok0 hok1 hm hQ =>
      hkdfExpandBssl_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ _ _ _
        (by dsimp only [hkdfExpandBsslSpec]
            rw [ite_eq_left ⟨hbvL.symm ▸ hokmMax, hok0, hok1⟩, hbvL]
            exact ⟨_, _, _, hbv0, hbv1, hm, hQ⟩))

@[expose] public def hkdfExtractBsslProc : NativeProc :=
  ⟨bsslHmacHkdfUnit, "hkdf_extract_sha256_bssl", hmacSha256Abi, hmacSha256Dom,
   hkdfExtractBsslPost, hkdfExtractBssl_callSpec⟩

@[expose] public def hkdfExpandBsslProc (okmLen : Nat) : NativeProc :=
  ⟨bsslHmacHkdfUnit, "hkdf_expand_sha256_bssl", hkdfExpandAbi okmLen, hkdfExpandBsslDom okmLen,
   hkdfExpandPost okmLen, hkdfExpandBssl_callSpec okmLen⟩

/-! ## 3. Parametric Realization Fidelity Theorems & `#assert_std3` -/

/-- Any realization of `bsslHmacHkdfUnit` computes `HMAC(key = salt, msg = secret)` for
`hkdf_extract_sha256_bssl(out, secret, salt)` — explicitly NOT `HMAC(secret, salt)` when
`secret = [0x0b], salt = [0x01]`. -/
public theorem realization_bssl_hkdf_extract_noncomm {sem : NativeSem}
    (R : Realization sem bsslHmacHkdfUnit) (hExp : "hkdf_extract_sha256_bssl" ∈ R.exports)
    {obs : NativeObs}
    (hdom : hmacSha256Dom #[[0x0b], [0x01]] = true)
    (hrun : R.image.Returns sem "hkdf_extract_sha256_bssl" hmacSha256Abi #[[0x0b], [0x01]] obs) :
    obs.rc = 1#64 ∧
    obs.outs[0]! = hmacSha256 [0x01] [0x0b] ∧
    obs.outs[0]! ≠ hmacSha256 [0x0b] [0x01] := by
  have hpost := CodeImage.post_of_returns (R.lift hExp hkdfExtractBssl_callSpec) hdom hrun
  dsimp only [hkdfExtractBsslPost, hmacLike32Post] at hpost
  have hi0 : (#[[0x0b], [0x01]] : NativeInputs)[0]! = [0x0b] := rfl
  have hi1 : (#[[0x0b], [0x01]] : NativeInputs)[1]! = [0x01] := rfl
  rw [hi0, hi1] at hpost
  refine ⟨hpost.1, hpost.2.2.2, ?_⟩
  rw [hpost.2.2.2]
  exact hkdfExtractBssl_noncomm_witness.2

/-- End-to-end BoringSSL Extract (`secret` before `salt`) → Expand composition on any target
`Realization`, including short PRKs. -/
public theorem realization_bssl_hkdf_extract_expand {sem₁ sem₂ : NativeSem}
    (R₁ : Realization sem₁ bsslHmacHkdfUnit) (R₂ : Realization sem₂ bsslHmacHkdfUnit)
    (hExp₁ : "hkdf_extract_sha256_bssl" ∈ R₁.exports)
    (hExp₂ : "hkdf_expand_sha256_bssl" ∈ R₂.exports)
    {secret salt info : List UInt8} {okmLen : Nat} {obsExt obsExp : NativeObs}
    (hdomExt : hmacSha256Dom #[secret, salt] = true)
    (hrunExt : R₁.image.Returns sem₁ "hkdf_extract_sha256_bssl"
      hmacSha256Abi #[secret, salt] obsExt)
    (hdomExp : hkdfExpandBsslDom okmLen #[obsExt.outs[0]!, info] = true)
    (hrunExp : R₂.image.Returns sem₂ "hkdf_expand_sha256_bssl"
      (hkdfExpandAbi okmLen) #[obsExt.outs[0]!, info] obsExp) :
    obsExt.rc = 1#64 ∧ obsExp.rc = 1#64 ∧
    obsExt.outs[0]! = hmacSha256 salt secret ∧
    obsExp.outs[0]! = hkdfSha256 salt secret info okmLen := by
  have hpost1 := CodeImage.post_of_returns (R₁.lift hExp₁ hkdfExtractBssl_callSpec) hdomExt hrunExt
  have hpost2 := CodeImage.post_of_returns
    (R₂.lift hExp₂ (hkdfExpandBssl_callSpec okmLen)) hdomExp hrunExp
  dsimp only [hkdfExtractBsslPost, hmacLike32Post] at hpost1
  dsimp only [hkdfExpandPost] at hpost2
  have hi0 : (#[secret, salt] : NativeInputs)[0]! = secret := rfl
  have hi1 : (#[secret, salt] : NativeInputs)[1]! = salt := rfl
  have hj0 : (#[obsExt.outs[0]!, info] : NativeInputs)[0]! = obsExt.outs[0]! := rfl
  have hj1 : (#[obsExt.outs[0]!, info] : NativeInputs)[1]! = info := rfl
  rw [hi0, hi1] at hpost1; rw [hj0, hj1, hpost1.2.2.2] at hpost2
  exact ⟨hpost1.1, hpost2.1, hpost1.2.2.2, by
    rw [hpost2.2.2.2, hkdfExtractBssl_eq_hkdfExtract]; rfl⟩

#assert_std3 bsslHmacHkdfMod_ok
#assert_std3 bsslHmacHkdfMod_ct_ok
#assert_std3 bsslHmacHkdf_all_doitSafe
#assert_std3 hkdfExtractBssl_wp_and_ct
#assert_std3 hkdfExpandBssl_wp_and_ct
#assert_std3 bsslHmacHkdfUnit
#assert_std3 hkdfExtractBssl_callSpec
#assert_std3 hkdfExpandBssl_callSpec
#assert_std3 realization_bssl_hkdf_extract_noncomm
#assert_std3 realization_bssl_hkdf_extract_expand

end LeanQbe.T.Examples.Crypto.HmacHkdf
