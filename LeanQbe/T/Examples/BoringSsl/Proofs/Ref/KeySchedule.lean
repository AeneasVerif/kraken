/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Transcript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.KeySchedule
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Crypto.Tls13.Spec
meta import LeanQbe.T.Examples.BoringSsl.Ref.Base
meta import LeanQbe.T.Examples.BoringSsl.Spec.Ref.KeySchedule

/-!
# Pure Soundness Proofs & KATs for `Transcript` & `KeySchedule` (`Proofs.Ref.KeySchedule`)

Extracted zero-axiom (`<= std3`, `0` sorry, `0` `public section`) transcript refinement,
stepwise key-schedule equivalence, digest-length invariants, `"traffic upd"` rotation bounds,
and secret zeroization theorems plus `#guard` key-rotation KAT.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec

open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref

/-! ## 1. `BoringTranscript` & `BufferedTranscript` Lemmas -/

public theorem BoringTranscript.getHash_length {t : BoringTranscript} {h : Tls13Hash}
    {d : List UInt8} (halg : t.hashAlg? = some h) (hget : t.getHash = some d) :
    d.length = h.digestLen := by
  simp [BoringTranscript.getHash, halg] at hget
  subst hget
  exact h.hash_length t.messages

public theorem BoringTranscript.update_append (t : BoringTranscript) (a b : List UInt8) :
    (t.update a).update b = t.update (a ++ b) := by
  simp [BoringTranscript.update, List.append_assoc]

public theorem BoringTranscript.updateForHrr_none_of_uninit {t : BoringTranscript}
    (h : t.hashAlg? = none) : t.updateForHrr = none := by
  simp [BoringTranscript.updateForHrr, h]

public theorem BoringTranscript.updateForHrr_spec {t t' : BoringTranscript} {h : Tls13Hash}
    (halg : t.hashAlg? = some h) (hupd : t.updateForHrr = some t') :
    t'.hashAlg? = some h ∧
    t'.messages = [tls3MtMessageHash, 0x00, 0x00, UInt8.ofNat h.digestLen] ++ h.hash t.messages ∧
    t'.messages.length = 4 + h.digestLen := by
  simp only [BoringTranscript.updateForHrr, halg, Option.some.injEq] at hupd
  subst hupd
  refine ⟨rfl, rfl, ?_⟩
  simp [Tls13Hash.hash_length]; omega

public theorem BufferedTranscript.initHash_clears_buffer {t t' : BufferedTranscript} {cid : UInt16}
    {c : Tls13Cipher} (herr : t.err = false) (hmd : t.md? = none) (hbc : t.hashedMsgs = [])
    (hcid : cipherFromId? cid = some c) (hres : t.initHash cid = (true, t')) :
    t'.buffer = [] ∧ t'.md? = some c.hash ∧ t'.toBoring = t.toBoring.initHash c.hash := by
  simp only [BufferedTranscript.initHash, herr, hmd, Option.isSome_none, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hcid, Prod.mk.injEq, true_and] at hres
  subst hres
  simp [BufferedTranscript.toBoring, BoringTranscript.initHash, hbc]

public theorem BufferedTranscript.updateForHrr_simulates {t t' : BufferedTranscript}
    {h : Tls13Hash} (herr : t.err = false) (hmd : t.md? = some h) (hbuf : t.buffer = [])
    (hres : t.updateForHrr = (true, t')) :
    t'.buffer = [] ∧ t.toBoring.updateForHrr = some t'.toBoring := by
  simp only [BufferedTranscript.updateForHrr, herr, hmd, Bool.false_eq_true, ↓reduceIte,
    Prod.mk.injEq, true_and] at hres
  subst hres
  simp [BufferedTranscript.toBoring, BoringTranscript.updateForHrr, hmd, hbuf]

/-! ## 2. `Tls13KsState` Equivalence, Length Invariants, & Zeroization -/

public theorem rotateTrafficSecret_length (h : Tls13Hash) (secret : List UInt8) :
    (rotateTrafficSecret h secret).length = h.digestLen :=
  hkdfExpandLabel_length h secret labelTrafficUpd [] h.digestLen (by cases h <;> decide)

/-- Stepwise `Tls13KsState` matches `computeKeySchedule` verbatim on all 1-RTT secrets. -/
public theorem ksState_matches_computeKeySchedule (c : Tls13Cipher) (pskOpt : Option (List UInt8))
    (ecdheShared chShHash chSfHash : List UInt8) :
    let ks := computeKeySchedule c pskOpt ecdheShared chShHash chSfHash
    let z := List.replicate c.hash.digestLen 0
    let st1 := ksAdvance (ksInit c pskOpt) ecdheShared
    let st2 := ksDeriveHandshake st1 chShHash
    let st3 := ksAdvance st2 z
    let st4 := ksDeriveApplication st3 chSfHash
    st2.clientHsSecret = ks.clientHsTraffic ∧
    st2.serverHsSecret = ks.serverHsTraffic ∧
    st4.clientTrafficSecret0 = ks.clientAppTraffic ∧
    st4.serverTrafficSecret0 = ks.serverAppTraffic := by
  dsimp only [ksInit, ksAdvance, ksDeriveHandshake, ksDeriveApplication, computeKeySchedule,
    deriveSecret]
  exact ⟨rfl, rfl, rfl, rfl⟩

public theorem zeroizeKs_allZero (ks : Tls13KsState) : ksAllZero (zeroizeKs ks) := by
  simp [ksAllZero, zeroizeKs]

public theorem ksInit_secret_length (c : Tls13Cipher) (pskOpt : Option (List UInt8)) :
    (ksInit c pskOpt).secret.length = c.hash.digestLen :=
  c.hash.hkdfExtract_length _ _

public theorem ksAdvance_secret_length (st : Tls13KsState) (ikm : List UInt8) :
    (ksAdvance st ikm).secret.length = st.cipher.hash.digestLen :=
  st.cipher.hash.hkdfExtract_length _ _

public theorem ksDeriveHandshake_lengths (st : Tls13KsState) (chShHash : List UInt8) :
    let st' := ksDeriveHandshake st chShHash
    st'.clientHsSecret.length = st.cipher.hash.digestLen ∧
    st'.serverHsSecret.length = st.cipher.hash.digestLen ∧
    st'.writeTrafficSecret.length = st.cipher.hash.digestLen ∧
    st'.readTrafficSecret.length = st.cipher.hash.digestLen := by
  dsimp only [ksDeriveHandshake]
  exact ⟨deriveSecret_length _ _ _ _, deriveSecret_length _ _ _ _,
    deriveSecret_length _ _ _ _, deriveSecret_length _ _ _ _⟩

public theorem ksDeriveApplication_lengths (st : Tls13KsState) (chSfHash : List UInt8) :
    let st' := ksDeriveApplication st chSfHash
    st'.clientTrafficSecret0.length = st.cipher.hash.digestLen ∧
    st'.serverTrafficSecret0.length = st.cipher.hash.digestLen ∧
    st'.exporterSecret.length = st.cipher.hash.digestLen := by
  dsimp only [ksDeriveApplication]
  exact ⟨deriveSecret_length _ _ _ _, deriveSecret_length _ _ _ _, deriveSecret_length _ _ _ _⟩

public theorem ksDeriveResumption_length (st : Tls13KsState) (chCfHash : List UInt8) :
    (ksDeriveResumption st chCfHash).resumptionMasterSecret.length = st.cipher.hash.digestLen :=
  deriveSecret_length _ _ _ _

public theorem ksFinishedMac_length (st : Tls13KsState) (isServer : Bool) (th : List UInt8) :
    (ksFinishedMac st isServer th).length = st.cipher.hash.digestLen :=
  st.cipher.hash.hmac_length _ _

public theorem ksRotateTrafficKey_max_reject (st : Tls13KsState) (isRead : Bool) (cnt : Nat)
    (hmax : cnt ≥ tls13MaxKeyUpdates) :
    ksRotateTrafficKey st isRead cnt = none := by
  simp [ksRotateTrafficKey, hmax]

public theorem ksRotateTrafficKey_ok_spec (st : Tls13KsState) (isRead : Bool) (cnt : Nat)
    (hlt : cnt < tls13MaxKeyUpdates) :
    ∃ st', ksRotateTrafficKey st isRead cnt = some (st', cnt + 1) ∧
      (if isRead then st'.readTrafficSecret.length else st'.writeTrafficSecret.length) =
        st.cipher.hash.digestLen := by
  have hge : ¬ (cnt ≥ tls13MaxKeyUpdates) := by omega
  cases isRead
  · exact ⟨{ st with writeTrafficSecret :=
        rotateTrafficSecret st.cipher.hash st.writeTrafficSecret },
      by simp [ksRotateTrafficKey, hge], by simpa using rotateTrafficSecret_length _ _⟩
  · exact ⟨{ st with readTrafficSecret :=
        rotateTrafficSecret st.cipher.hash st.readTrafficSecret },
      by simp [ksRotateTrafficKey, hge], by simpa using rotateTrafficSecret_length _ _⟩

public theorem zeroizeKs_idempotent (ks : Tls13KsState) :
    zeroizeKs (zeroizeKs ks) = zeroizeKs ks := by
  simp [zeroizeKs]

-- `"traffic upd"` key rotation (`tls13_rotate_traffic_key`) KAT (`#guard`).
#guard
  let sec0 := Crypto.Tls13.rfc8448ExpectedKeySchedule.clientAppTraffic
  let sec1 := rotateTrafficSecret .sha256 sec0
  let keys1 := Crypto.Tls13.deriveTrafficKeys .aes128GcmSha256 sec1
  sec1.length == 32 && keys1.key.length == 16 && keys1.iv.length == 12 && sec1 != sec0

#assert_std3 BoringTranscript.getHash_length
#assert_std3 BoringTranscript.update_append
#assert_std3 BoringTranscript.updateForHrr_none_of_uninit
#assert_std3 BoringTranscript.updateForHrr_spec
#assert_std3 BufferedTranscript.initHash_clears_buffer
#assert_std3 BufferedTranscript.updateForHrr_simulates
#assert_std3 rotateTrafficSecret_length
#assert_std3 ksState_matches_computeKeySchedule
#assert_std3 zeroizeKs_allZero
#assert_std3 ksInit_secret_length
#assert_std3 ksAdvance_secret_length
#assert_std3 ksDeriveHandshake_lengths
#assert_std3 ksDeriveApplication_lengths
#assert_std3 ksDeriveResumption_length
#assert_std3 ksFinishedMac_length
#assert_std3 ksRotateTrafficKey_max_reject
#assert_std3 ksRotateTrafficKey_ok_spec
#assert_std3 zeroizeKs_idempotent

end LeanQbe.T.Examples.BoringSsl.Spec
