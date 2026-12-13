/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha384.Cert
public import LeanQbe.T.Examples.Crypto.Tls13.Cert
public import LeanQbe.T.MainHints
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Shared Arch-Free `Sha384` & `Tls13` `Realization` Contracts & Lifts
(`BoringSslTls13DualCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken ISA imports, `0` hub imports, `<= std3`):
1. Dual arch-isolation guard (`checkEnvNoArmOrVll` + `checkEnvNoX64OrVll`).
2. Shared `compileClosedMod` / `hasSubstr` helpers for live 8-unit ELF64 `.o` emission tests.
3. Shared `Realization sem sha384Unit` soundness, tamper-rejection, totality, consistency, and
   HKDF-SHA384 extract-then-expand composition lifts.
4. Shared `Realization` lifts for TLS 1.3 key schedules (`tls13KeySched256Unit`,
   `tls13KeySched384Unit`) and all 3 RFC 8446 TLS 1.3 record-layer cipher suites
   (`.aes128GcmSha256`, `.aes256GcmSha384`, `.chacha20Poly1305Sha256`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13DualCommon

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Sha384
open LeanQbe.T.Examples.Crypto.Sha384.Spec
open LeanQbe.T.Examples.Crypto.Tls13

/-! ## 1. Compile-Time Dual Arch-Isolation Guard (`0` Arm64 / `0` X64 / `0` Vll Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArmOrVll "BoringSslTls13DualCommon"
  checkEnvNoX64OrVll "BoringSslTls13DualCommon"
end

/-! ## 2. Shared Helpers & Arch-Neutral `Realization` Contract Propositions -/

@[expose] public section

def hasSubstr (s sub : String) : Bool := (s.splitOn sub).length > 1

def compileClosedMod (I : Isa) (lt : LegalTarget) (raBytes : Nat) (mod : Module) :
    Except String (List Sym × List I.Directive) := do
  let fns := mod.fns
  let hints := fns.map (Fn.computeHints I lt)
  let (code, _) ← compileModule I lt raBytes [] [] 0 fns hints
  return (fns.map Fn.name, code)

def Sha384HashSoundProp {sem : NativeSem} (R : Realization sem sha384Unit) : Prop :=
  ∀ {ins : NativeInputs} {obs : NativeObs}, sha384HashDom ins = true →
    R.image.Returns sem "sha384_hash" sha384HashAbi ins obs → sha384HashPost ins obs

def HmacSha384SoundProp {sem : NativeSem} (R : Realization sem sha384Unit) : Prop :=
  ∀ {ins : NativeInputs} {obs : NativeObs}, hmacSha384Dom ins = true →
    R.image.Returns sem "hmac_sha384" hmacSha384Abi ins obs → hmacSha384Post ins obs

def HmacSha384VerifySoundProp {sem : NativeSem} (R : Realization sem sha384Unit) : Prop :=
  ∀ {ins : NativeInputs} {obs : NativeObs}, hmacSha384VerifyDom ins = true →
    R.image.Returns sem "hmac_sha384_verify" hmacSha384VerifyAbi ins obs →
    hmacSha384VerifyPost ins obs

def HmacSha384VerifyTamperProp {sem : NativeSem} (R : Realization sem sha384Unit) : Prop :=
  ∀ {badTag key msg : List UInt8} {obs : NativeObs},
    badTag ≠ hmacSha384 key msg →
    hmacSha384VerifyDom #[badTag, key, msg] = true →
    R.image.Returns sem "hmac_sha384_verify" hmacSha384VerifyAbi #[badTag, key, msg] obs →
    obs.rc = 0#64

def HkdfExtractSha384SoundProp {sem : NativeSem} (R : Realization sem sha384Unit) : Prop :=
  ∀ {ins : NativeInputs} {obs : NativeObs}, hmacSha384Dom ins = true →
    R.image.Returns sem "hkdf_extract_sha384" hmacSha384Abi ins obs →
    hkdfExtractSha384Post ins obs

def HkdfExpandSha384SoundProp {sem : NativeSem} (R : Realization sem sha384Unit) : Prop :=
  ∀ (okmLen : Nat) {ins : NativeInputs} {obs : NativeObs},
    hkdfExpandSha384Dom okmLen ins = true →
    R.image.Returns sem "hkdf_expand_sha384" (hkdfExpandSha384Abi okmLen) ins obs →
    hkdfExpandSha384Post okmLen ins obs

def Sha384HashReturnsProp {sem : NativeSem} (R : Realization sem sha384Unit) : Prop :=
  ∀ {msg : List UInt8}, msg.length ≤ 2 ^ 30 →
    ∃ obs, R.image.Returns sem "sha384_hash" sha384HashAbi #[msg] obs ∧
      sha384HashProc.Returns #[msg] obs ∧ sha384HashPost #[msg] obs

def HmacSha384ReturnsProp {sem : NativeSem} (R : Realization sem sha384Unit) : Prop :=
  ∀ {key msg : List UInt8}, key.length ≤ 2 ^ 30 → msg.length ≤ 2 ^ 30 →
    ∃ obs, R.image.Returns sem "hmac_sha384" hmacSha384Abi #[key, msg] obs ∧
      hmacSha384Proc.Returns #[key, msg] obs ∧ hmacSha384Post #[key, msg] obs

def HkdfExtractSha384ReturnsProp {sem : NativeSem} (R : Realization sem sha384Unit) : Prop :=
  ∀ {salt ikm : List UInt8}, salt.length ≤ 2 ^ 30 → ikm.length ≤ 2 ^ 30 →
    ∃ obs, R.image.Returns sem "hkdf_extract_sha384" hmacSha384Abi #[salt, ikm] obs ∧
      hkdfExtractSha384Proc.Returns #[salt, ikm] obs ∧ hkdfExtractSha384Post #[salt, ikm] obs

def Sha384HashConsistentProp : Prop :=
  ∀ {msg : List UInt8}, msg.length ≤ 2 ^ 30 →
    ¬ QbeCallSpec sha384Unit "sha384_hash" sha384HashAbi sha384HashDom (fun _ _ => False)

def HkdfSha384ExtractExpandProp {sem : NativeSem} (R : Realization sem sha384Unit) : Prop :=
  ∀ {salt ikm info : List UInt8} {okmLen : Nat} {obsExt obsExp : NativeObs},
    hmacSha384Dom #[salt, ikm] = true →
    R.image.Returns sem "hkdf_extract_sha384" hmacSha384Abi #[salt, ikm] obsExt →
    hkdfExpandSha384Dom okmLen #[obsExt.outs[0]!, info] = true →
    R.image.Returns sem "hkdf_expand_sha384"
      (hkdfExpandSha384Abi okmLen) #[obsExt.outs[0]!, info] obsExp →
    obsExt.rc = 1#64 ∧ obsExp.rc = 1#64 ∧
    obsExt.outs[0]! = hkdfExtractSha384 salt ikm ∧
    obsExp.outs[0]! = hkdfSha384 salt ikm info okmLen

def Ks256SoundProp {sem : NativeSem} (R : Realization sem tls13KeySched256Unit) : Prop :=
  ∀ {ins : NativeInputs} {obs : NativeObs}, tls13KeySched256Dom ins = true →
    R.image.Returns sem "tls13_key_schedule_sha256" tls13KeySched256Abi ins obs →
    tls13KeySched256Post ins obs

def Ks256ReturnsProp {sem : NativeSem} (R : Realization sem tls13KeySched256Unit) : Prop :=
  ∀ {ecdhe32 chSh32 chSf32 : List UInt8},
    ecdhe32.length = 32 → chSh32.length = 32 → chSf32.length = 32 →
    ∃ obs,
      R.image.Returns sem "tls13_key_schedule_sha256"
        tls13KeySched256Abi #[ecdhe32, chSh32, chSf32] obs ∧
      tls13KeySched256Post #[ecdhe32, chSh32, chSf32] obs

def Ks256ConsistentProp : Prop :=
  ∀ {ecdhe32 chSh32 chSf32 : List UInt8},
    ecdhe32.length = 32 → chSh32.length = 32 → chSf32.length = 32 →
    ¬ QbeCallSpec tls13KeySched256Unit "tls13_key_schedule_sha256" tls13KeySched256Abi
        tls13KeySched256Dom (fun _ _ => False)

def Ks384SoundProp {sem : NativeSem} (R : Realization sem tls13KeySched384Unit) : Prop :=
  ∀ {ins : NativeInputs} {obs : NativeObs}, tls13KeySched384Dom ins = true →
    R.image.Returns sem "tls13_key_schedule_sha384" tls13KeySched384Abi ins obs →
    tls13KeySched384Post ins obs

def Ks384ReturnsProp {sem : NativeSem} (R : Realization sem tls13KeySched384Unit) : Prop :=
  ∀ {ecdhe32 chSh48 chSf48 : List UInt8},
    ecdhe32.length = 32 → chSh48.length = 48 → chSf48.length = 48 →
    ∃ obs,
      R.image.Returns sem "tls13_key_schedule_sha384"
        tls13KeySched384Abi #[ecdhe32, chSh48, chSf48] obs ∧
      tls13KeySched384Post #[ecdhe32, chSh48, chSf48] obs

def Ks384ConsistentProp : Prop :=
  ∀ {ecdhe32 chSh48 chSf48 : List UInt8},
    ecdhe32.length = 32 → chSh48.length = 48 → chSf48.length = 48 →
    ¬ QbeCallSpec tls13KeySched384Unit "tls13_key_schedule_sha384" tls13KeySched384Abi
        tls13KeySched384Dom (fun _ _ => False)

def Tls13RecordSealSoundProp (c : Tls13Cipher) {sem : NativeSem}
    (R : Realization sem (tls13RecordUnit c)) : Prop :=
  ∀ (seqNum : UInt64) (contentLen : Nat) (ctype : UInt8) (padZeros : Nat)
    {ins : NativeInputs} {obs : NativeObs},
    tls13RecordSealDom c seqNum contentLen ctype padZeros ins = true →
    R.image.Returns sem (tls13RecordSealSym c)
      (tls13RecordSealAbi c seqNum contentLen ctype padZeros) ins obs →
    tls13RecordSealPost c seqNum contentLen ctype padZeros ins obs

def Tls13RecordOpenSoundProp (c : Tls13Cipher) {sem : NativeSem}
    (R : Realization sem (tls13RecordUnit c)) : Prop :=
  ∀ (seqNum : UInt64) (recLen : Nat) {ins : NativeInputs} {obs : NativeObs},
    tls13RecordOpenDom c seqNum recLen ins = true →
    R.image.Returns sem (tls13RecordOpenSym c)
      (tls13RecordOpenAbi c seqNum recLen) ins obs →
    tls13RecordOpenPost c seqNum recLen ins obs

def Tls13RecordRoundtripProp (c : Tls13Cipher) {sem : NativeSem}
    (R : Realization sem (tls13RecordUnit c)) : Prop :=
  ∀ {keyIv content : List UInt8} {seqNum : UInt64} {ctype : UInt8} {padZeros : Nat}
    {obsSeal obsOpen : NativeObs},
    tls13RecordSealDom c seqNum content.length ctype padZeros #[keyIv, content] = true →
    R.image.Returns sem (tls13RecordSealSym c)
      (tls13RecordSealAbi c seqNum content.length ctype padZeros) #[keyIv, content] obsSeal →
    tls13RecordOpenDom c seqNum (5 + (content.length + 1 + padZeros + 16))
      #[keyIv, obsSeal.outs[0]!] = true →
    R.image.Returns sem (tls13RecordOpenSym c)
      (tls13RecordOpenAbi c seqNum (5 + (content.length + 1 + padZeros + 16)))
      #[keyIv, obsSeal.outs[0]!] obsOpen →
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧
    obsOpen.outs[0]! = tls13UnpadMetaBytes content.length ctype ++
      tls13PackInnerPlaintext content ctype padZeros ∧
    obsOpen.outs[0]!.take 16 = tls13UnpadMetaBytes content.length ctype ∧
    (obsOpen.outs[0]!.drop 16).take content.length = content

def Tls13RecordTamperRejectProp (c : Tls13Cipher) {sem : NativeSem}
    (R : Realization sem (tls13RecordUnit c)) : Prop :=
  ∀ {keyIv content : List UInt8} {seqNum : UInt64} {ctype : UInt8} {padZeros tagIdx : Nat}
    {mask : UInt8} {obsSeal obsOpen : NativeObs},
    tagIdx < 16 → mask ≠ 0 →
    tls13RecordSealDom c seqNum content.length ctype padZeros #[keyIv, content] = true →
    R.image.Returns sem (tls13RecordSealSym c)
      (tls13RecordSealAbi c seqNum content.length ctype padZeros) #[keyIv, content] obsSeal →
    tls13RecordOpenDom c seqNum (5 + (content.length + 1 + padZeros + 16))
      #[keyIv, tamperRecordTag obsSeal.outs[0]! tagIdx mask] = true →
    R.image.Returns sem (tls13RecordOpenSym c)
      (tls13RecordOpenAbi c seqNum (5 + (content.length + 1 + padZeros + 16)))
      #[keyIv, tamperRecordTag obsSeal.outs[0]! tagIdx mask] obsOpen →
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 0#64 ∧
    obsOpen.outs[0]! = List.replicate (16 + (content.length + 1 + padZeros)) 0

end

/-! ## 3. Shared Domain Lemmas & Generic `Realization` Lifting Theorems -/

public section

theorem sha384Hash_sound_of {sem : NativeSem} (R : Realization sem sha384Unit)
    (hExp : R.exports = sha384Exports) : Sha384HashSoundProp R :=
  fun hd hr => sha384Hash_realized_sound R (by rw [hExp]; decide) hd hr

theorem hmacSha384_sound_of {sem : NativeSem} (R : Realization sem sha384Unit)
    (hExp : R.exports = sha384Exports) : HmacSha384SoundProp R :=
  fun hd hr => hmacSha384_realized_sound R (by rw [hExp]; decide) hd hr

theorem hmacSha384Verify_sound_of {sem : NativeSem} (R : Realization sem sha384Unit)
    (hExp : R.exports = sha384Exports) : HmacSha384VerifySoundProp R :=
  fun hd hr => hmacSha384Verify_realized_sound R (by rw [hExp]; decide) hd hr

theorem hmacSha384Verify_tamper_of {sem : NativeSem} (R : Realization sem sha384Unit)
    (hExp : R.exports = sha384Exports) : HmacSha384VerifyTamperProp R :=
  fun hne hd hr => realization_hmac384_verify_tamper_reject R (by rw [hExp]; decide) hne hd hr

theorem hkdfExtractSha384_sound_of {sem : NativeSem} (R : Realization sem sha384Unit)
    (hExp : R.exports = sha384Exports) : HkdfExtractSha384SoundProp R :=
  fun hd hr => hkdfExtractSha384_realized_sound R (by rw [hExp]; decide) hd hr

theorem hkdfExpandSha384_sound_of {sem : NativeSem} (R : Realization sem sha384Unit)
    (hExp : R.exports = sha384Exports) : HkdfExpandSha384SoundProp R :=
  fun n {_ _} hd hr => hkdfExpandSha384_realized_sound R n (by rw [hExp]; decide) hd hr

theorem sha384Hash_returns_of {sem : NativeSem} (R : Realization sem sha384Unit)
    (hExp : R.exports = sha384Exports) : Sha384HashReturnsProp R :=
  fun hm => sha384Hash_exists_returns R (by rw [hExp]; decide) hm

theorem hmacSha384_returns_of {sem : NativeSem} (R : Realization sem sha384Unit)
    (hExp : R.exports = sha384Exports) : HmacSha384ReturnsProp R :=
  fun hk hm => hmacSha384_exists_returns R (by rw [hExp]; decide) hk hm

theorem hkdfExtractSha384_returns_of {sem : NativeSem} (R : Realization sem sha384Unit)
    (hExp : R.exports = sha384Exports) : HkdfExtractSha384ReturnsProp R :=
  fun hs hi => hkdfExtractSha384_exists_returns R (by rw [hExp]; decide) hs hi

theorem sha384Hash_consistent_of {sem : NativeSem} (R : Realization sem sha384Unit)
    (hExp : R.exports = sha384Exports) : Sha384HashConsistentProp :=
  fun {msg} hm => R.consistent (P := sha384HashProc) (ins := #[msg])
    (by rw [hExp]; decide) (sha384HashDom_of_bytes msg hm)

theorem hkdf384_extract_expand_of {sem : NativeSem} (R : Realization sem sha384Unit)
    (hExp : R.exports = sha384Exports) : HkdfSha384ExtractExpandProp R :=
  fun hd1 hr1 hd2 hr2 =>
    realization_hkdf_extract_expand384 R R (by rw [hExp]; decide) (by rw [hExp]; decide)
      hd1 hr1 hd2 hr2

theorem tls13KeySched256Dom_of_len {ecdhe32 chSh32 chSf32 : List UInt8}
    (h0 : ecdhe32.length = 32) (h1 : chSh32.length = 32) (h2 : chSf32.length = 32) :
    tls13KeySched256Dom #[ecdhe32, chSh32, chSf32] = true := by
  simp only [tls13KeySched256Dom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, tls13KeySched256Abi, NativeAbi.ofArgs,
      tls13KeySched256WorkBytes]
  · simp [tls13KeySched256Abi, NativeAbi.ofArgs, tls13KeySched256WorkBytes,
      maxNativeArenaBytes, h0, h1, h2]

theorem ks256_sound_of {sem : NativeSem} (R : Realization sem tls13KeySched256Unit)
    (hExp : R.exports = tls13KeySched256Exports) : Ks256SoundProp R :=
  fun hd hr => tls13KeySched256_realized_sound R (hExp ▸ List.mem_cons_self) hd hr

theorem ks256_exists_returns_of {sem : NativeSem} (R : Realization sem tls13KeySched256Unit)
    (hExp : R.exports = tls13KeySched256Exports) : Ks256ReturnsProp R :=
  fun h0 h1 h2 => CodeImage.exists_returns_of_spec
    (R.lift (hExp ▸ List.mem_cons_self) tls13KeySched256_callSpec)
    (tls13KeySched256Dom_of_len h0 h1 h2)

theorem ks256_consistent_of {sem : NativeSem} (R : Realization sem tls13KeySched256Unit)
    (hExp : R.exports = tls13KeySched256Exports) : Ks256ConsistentProp :=
  fun h0 h1 h2 h => CodeImage.domOk_not_spec_false (tls13KeySched256Dom_of_len h0 h1 h2)
    (R.lift (hExp ▸ List.mem_cons_self) h)

theorem tls13KeySched384Dom_of_len {ecdhe32 chSh48 chSf48 : List UInt8}
    (h0 : ecdhe32.length = 32) (h1 : chSh48.length = 48) (h2 : chSf48.length = 48) :
    tls13KeySched384Dom #[ecdhe32, chSh48, chSf48] = true := by
  simp only [tls13KeySched384Dom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, tls13KeySched384Abi, NativeAbi.ofArgs,
      tls13KeySched384WorkBytes]
  · simp [tls13KeySched384Abi, NativeAbi.ofArgs, tls13KeySched384WorkBytes,
      maxNativeArenaBytes, h0, h1, h2]

theorem ks384_sound_of {sem : NativeSem} (R : Realization sem tls13KeySched384Unit)
    (hExp : R.exports = tls13KeySched384Exports) : Ks384SoundProp R :=
  fun hd hr => tls13KeySched384_realized_sound R (hExp ▸ List.mem_cons_self) hd hr

theorem ks384_exists_returns_of {sem : NativeSem} (R : Realization sem tls13KeySched384Unit)
    (hExp : R.exports = tls13KeySched384Exports) : Ks384ReturnsProp R :=
  fun h0 h1 h2 => CodeImage.exists_returns_of_spec
    (R.lift (hExp ▸ List.mem_cons_self) tls13KeySched384_callSpec)
    (tls13KeySched384Dom_of_len h0 h1 h2)

theorem ks384_consistent_of {sem : NativeSem} (R : Realization sem tls13KeySched384Unit)
    (hExp : R.exports = tls13KeySched384Exports) : Ks384ConsistentProp :=
  fun h0 h1 h2 h => CodeImage.domOk_not_spec_false (tls13KeySched384Dom_of_len h0 h1 h2)
    (R.lift (hExp ▸ List.mem_cons_self) h)

theorem tls13RecordSeal_sound_of (c : Tls13Cipher) {sem : NativeSem}
    (R : Realization sem (tls13RecordUnit c))
    (hExp : R.exports = [tls13RecordSealSym c, tls13RecordOpenSym c]) :
    Tls13RecordSealSoundProp c R :=
  fun seq cl ct pz {_ _} hd hr =>
    tls13RecordSeal_realized_sound c R (hExp ▸ List.mem_cons_self) seq cl ct pz hd hr

theorem tls13RecordOpen_sound_of (c : Tls13Cipher) {sem : NativeSem}
    (R : Realization sem (tls13RecordUnit c))
    (hExp : R.exports = [tls13RecordSealSym c, tls13RecordOpenSym c]) :
    Tls13RecordOpenSoundProp c R :=
  fun seq rl {_ _} hd hr =>
    tls13RecordOpen_realized_sound c R
      (hExp ▸ List.mem_cons_of_mem _ List.mem_cons_self) seq rl hd hr

theorem tls13Record_roundtrip_of (c : Tls13Cipher) {sem : NativeSem}
    (R : Realization sem (tls13RecordUnit c))
    (hExp : R.exports = [tls13RecordSealSym c, tls13RecordOpenSym c]) :
    Tls13RecordRoundtripProp c R :=
  fun hdS hrS hdO hrO =>
    realization_tls13Record_roundtrip c R R (hExp ▸ List.mem_cons_self)
      (hExp ▸ List.mem_cons_of_mem _ List.mem_cons_self) hdS hrS hdO hrO

theorem tls13Record_tamper_reject_of (c : Tls13Cipher) {sem : NativeSem}
    (R : Realization sem (tls13RecordUnit c))
    (hExp : R.exports = [tls13RecordSealSym c, tls13RecordOpenSym c]) :
    Tls13RecordTamperRejectProp c R :=
  fun ht hm hdS hrS hdO hrO =>
    realization_tls13Record_tamper_reject c R R (hExp ▸ List.mem_cons_self)
      (hExp ▸ List.mem_cons_of_mem _ List.mem_cons_self) ht hm hdS hrS hdO hrO

end

private theorem bssl_tls13_dual_common_std3 : True :=
  let _ := @sha384Hash_sound_of
  let _ := @hmacSha384_sound_of
  let _ := @hmacSha384Verify_sound_of
  let _ := @hmacSha384Verify_tamper_of
  let _ := @hkdfExtractSha384_sound_of
  let _ := @hkdfExpandSha384_sound_of
  let _ := @sha384Hash_returns_of
  let _ := @hmacSha384_returns_of
  let _ := @hkdfExtractSha384_returns_of
  let _ := @sha384Hash_consistent_of
  let _ := @hkdf384_extract_expand_of
  let _ := @ks256_sound_of
  let _ := @ks256_exists_returns_of
  let _ := @ks256_consistent_of
  let _ := @ks384_sound_of
  let _ := @ks384_exists_returns_of
  let _ := @ks384_consistent_of
  let _ := @tls13RecordSeal_sound_of
  let _ := @tls13RecordOpen_sound_of
  let _ := @tls13Record_roundtrip_of
  let _ := @tls13Record_tamper_reject_of
  trivial

#assert_std3 bssl_tls13_dual_common_std3

end LeanQbeTest.T.BoringSslTls13DualCommon
