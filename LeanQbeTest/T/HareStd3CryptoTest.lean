/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.HareCrypto.Cert
import LeanQbe.T.FlatInterp
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.PrintC
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import Lean.Meta
meta import LeanQbe.T.Examples.HareCrypto.Cert
meta import LeanQbe.T.Examples.HareCrypto.CryptoBridge
meta import LeanQbe.T.Examples.Crypto.Sha256.Spec
meta import LeanQbe.T.Examples.Crypto.ChaChaPoly.Spec
meta import LeanQbe.T.Examples.Crypto.Ed25519.Spec
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.Std3Guard

/-!
# HARE-STD-3 End-to-End Composition Test (`HareStd3CryptoTest`)

Verifies `hareCryptoSuiteUnit` (`cryptoCMod.linkExits hareCryptoSuiteMod.toT`, `<= std3`,
`0` arch imports, `0` `sorry`, M6 private-import leaf test):
1. Architecture-isolation and `#assert_std3` axiom audit on linked `ModuleOk.linkExits` certs.
2. `FlatInterp` (`interpModule`) KAT, boundary, error-code, tamper-zeroization, and key/work
   buffer wipe verification across all 9 composed Hare functions (`hare_sha256`,
   `hare_sha256_prefix`, `hare_poly1305`, `hare_aead_seal`, `hare_aead_open`,
   `hare_seed_aead_seal`, `hare_seed_aead_open`, `hare_ed25519_pubkey`,
   `hare_ed25519_scalar_reduce`).
3. `FastInterp` (`VerifiedMod.ofCompile`, `.fuse`, `.pack64`) execution via proof-carrying
   `VerifiedMod.entry` + `runVerifiedPackedWith` (`VM.runSafe`) over linked C entrypoints AND
   `AVM.run` / `compileSound` over the compiled Hare+Crypto wrappers.
4. `PrintC` (`ppTModule`, `ppTHeader`) + `clang -std=c99 -O2 -Wall -Wextra -Werror` under ASan +
   UBSan (`-fsanitize=address,undefined -fno-sanitize-recover=all`) executing all 9 Hare C99 APIs.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HareStd3CryptoTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.HareCrypto
open LeanQbe.T.Examples.Crypto.Sha256
open LeanQbe.T.Examples.Crypto.ChaChaPoly
open LeanQbe.T.Examples.Crypto.Ed25519

/-! ## 1. Architecture-Isolation Guard & `<= std3` Axiom Audit -/

#assert_std3 LeanQbe.T.ModuleOk.linkExits
#assert_std3 LeanQbe.T.Examples.HareCrypto.cryptoCMod_ok
#assert_std3 LeanQbe.T.Examples.HareCrypto.hareSha256Mod_linked_ok
#assert_std3 LeanQbe.T.Examples.HareCrypto.hareChaChaMod_linked_ok
#assert_std3 LeanQbe.T.Examples.HareCrypto.hareEd25519Mod_linked_ok
#assert_std3 LeanQbe.T.Examples.HareCrypto.hareCryptoSuiteMod_linked_ok
#assert_std3 LeanQbe.T.Examples.HareCrypto.hareCryptoSuiteUnit

meta section
open Lean Meta

private def allowedStd3 : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def hasForbiddenArchImport (m : Name) : Bool :=
  let s := m.toString
  (s.splitOn "X64").length > 1 || (s.splitOn "Arm64").length > 1 ||
  (s.splitOn "Amd64").length > 1 || (s.splitOn "Realize").length > 1

#eval show MetaM Unit from do
  let env ← getEnv
  for nm in env.header.moduleNames do
    if hasForbiddenArchImport nm then
      throwError "forbidden arch import in HareStd3CryptoTest: {nm}"
  for tgt in
      [ `LeanQbe.T.Examples.HareCrypto.CryptoBridge
      , `LeanQbe.T.Examples.HareCrypto.Cert ] do
    let some _ := env.getModuleIdx? tgt
      | throwError "module not loaded: {tgt}"
    for nm in env.allImportedModuleNames.toList do
      if hasForbiddenArchImport nm then
        throwError "forbidden arch transitive import ({tgt}): {nm}"
  for d in
      [ ``LeanQbe.T.ModuleOk.linkExits
      , ``LeanQbe.T.Examples.HareCrypto.cryptoCMod_ok
      , ``LeanQbe.T.Examples.HareCrypto.hareSha256Mod_linked_ok
      , ``LeanQbe.T.Examples.HareCrypto.hareChaChaMod_linked_ok
      , ``LeanQbe.T.Examples.HareCrypto.hareEd25519Mod_linked_ok
      , ``LeanQbe.T.Examples.HareCrypto.hareCryptoSuiteMod_linked_ok
      , ``LeanQbe.T.Examples.HareCrypto.hareCryptoSuiteUnit ] do
    for ax in ← collectAxioms d do
      unless allowedStd3.contains ax do
        throwError "{d}: axiom outside std3: {ax}"

end

/-! ## 2. `FlatInterp` Execution of Linked `hareCryptoSuiteUnit` Wrappers -/

private def resTy : List Ty := [.bool, .bits 8]

private def memWriteBytes (m : Mem 64) (p : BitVec 64) (bs : List UInt8) : Mem 64 :=
  (bs.zipIdx 0).foldl (fun acc (b, i) =>
    storeMem acc i8 (p + BitVec.ofNat 64 i) b.toBitVec) m

private def memReadBytes (m : Mem 64) (p : BitVec 64) (n : Nat) : List UInt8 :=
  (List.range n).map fun i =>
    UInt8.ofBitVec ((loadVal m i8 (p + BitVec.ofNat 64 i)).getD 0#8)

private def memWriteSliceAt (m : Mem 64) (hdrAddr dataPtr : BitVec 64) (len cap : Nat) :
    Mem 64 :=
  let m1 := storeMem m i64 hdrAddr dataPtr
  let m2 := storeMem m1 i64 (hdrAddr + 8#64) (BitVec.ofNat 64 len)
  storeMem m2 i64 (hdrAddr + 16#64) (BitVec.ofNat 64 cap)

private def setupReqMem (slices : List (BitVec 64 × List UInt8))
    (reqAddr : BitVec 64 := 0x100#64) : Mem 64 :=
  (slices.zipIdx 0).foldl (fun m ((ptr, bs), idx) =>
    let m1 := memWriteSliceAt m (reqAddr + BitVec.ofNat 64 (24 * idx)) ptr bs.length bs.length
    if ptr == 0#64 then m1 else memWriteBytes m1 ptr bs) (∅ : Mem 64)

private def runSuiteFlat (sym : Sym) (fuel : Nat) (slices : List (BitVec 64 × List UInt8))
    (reqAddr : BitVec 64 := 0x100#64) : Option (Bool × BitVec 8 × Mem 64) :=
  match interpModule hareCryptoSuiteUnit.mod fuel sym [i64] resTy (reqAddr, ())
      (setupReqMem slices reqAddr) with
  | .ok (tag, code, ()) m' => some (tag, code, m')
  | _ => none

private def checkSuiteFlatOk (sym : Sym) (fuel : Nat) (slices : List (BitVec 64 × List UInt8))
    (checks : Mem 64 → Bool) : Bool :=
  match runSuiteFlat sym fuel slices with
  | some (true, 0#8, m') => checks m'
  | _ => false

private def checkSuiteFlatErr (sym : Sym) (fuel : Nat) (slices : List (BitVec 64 × List UInt8))
    (expErr : BitVec 8) (checks : Mem 64 → Bool := fun _ => true) : Bool :=
  match runSuiteFlat sym fuel slices with
  | some (false, code, m') => code == expErr && checks m'
  | _ => false

private def zBytes (n : Nat) (v : UInt8 := 0xa5) : List UInt8 := List.replicate n v

-- NIST SHA-256 `""`, `"abc"`, `"abcdbcde..."` + 192B work zeroization + boundary/error checks
#guard checkSuiteFlatOk "hare_sha256" 50000
  [(0x1000#64, zBytes 32), (0#64, []), (0x3000#64, zBytes 192)]
  fun m' => memReadBytes m' 0x1000#64 32 == vecEmptyExpected &&
    memReadBytes m' 0x3000#64 192 == List.replicate 192 0

#guard checkSuiteFlatOk "hare_sha256" 50000
  [(0x1000#64, zBytes 32), (0x2000#64, vecAbcMsg), (0x3000#64, zBytes 200)]
  fun m' => memReadBytes m' 0x1000#64 32 == vecAbcExpected &&
    memReadBytes m' 0x3000#64 200 == List.replicate 192 0 ++ List.replicate 8 0xa5

#guard checkSuiteFlatOk "hare_sha256" 50000
  [(0x1000#64, zBytes 32), (0x2000#64, vec448Msg), (0x3000#64, zBytes 192)]
  fun m' => memReadBytes m' 0x1000#64 32 == vec448Expected &&
    memReadBytes m' 0x3000#64 192 == List.replicate 192 0

#guard checkSuiteFlatOk "hare_sha256_prefix" 50000
  [(0x1000#64, zBytes 40 0x33), (0x2000#64, vecAbcMsg), (0x3000#64, zBytes 192)]
  fun m' => memReadBytes m' 0x1000#64 40 == vecAbcExpected ++ List.replicate 8 0x33 &&
    memReadBytes m' 0x3000#64 192 == List.replicate 192 0

#guard checkSuiteFlatErr "hare_sha256" 1000
  [(0x1000#64, zBytes 31), (0x2000#64, vecAbcMsg), (0x3000#64, zBytes 192)] errInvalidLen
#guard checkSuiteFlatErr "hare_sha256" 1000
  [(0x1000#64, zBytes 32), (0x2000#64, vecAbcMsg), (0x3000#64, zBytes 191)] errSmallBuf
#guard checkSuiteFlatErr "hare_sha256_prefix" 1000
  [(0x1000#64, zBytes 31), (0x2000#64, vecAbcMsg), (0x3000#64, zBytes 192)] errSmallBuf

-- RFC 8439 §2.5.2 Poly1305 + 56B work zeroization + error cases
#guard checkSuiteFlatOk "hare_poly1305" 50000
  [(0x1000#64, zBytes 16), (0x2000#64, rfc8439_poly1305_key),
   (0x3000#64, rfc8439_poly1305_msg), (0x4000#64, zBytes 56)]
  fun m' => memReadBytes m' 0x1000#64 16 == rfc8439_poly1305_expected_tag &&
    memReadBytes m' 0x4000#64 56 == List.replicate 56 0

#guard checkSuiteFlatErr "hare_poly1305" 1000
  [(0x1000#64, zBytes 16), (0x2000#64, zBytes 31),
   (0x3000#64, rfc8439_poly1305_msg), (0x4000#64, zBytes 56)] errInvalidLen
#guard checkSuiteFlatErr "hare_poly1305" 1000
  [(0x1000#64, zBytes 16), (0x2000#64, rfc8439_poly1305_key),
   (0x3000#64, rfc8439_poly1305_msg), (0x4000#64, zBytes 55)] errSmallBuf

-- RFC 8439 §2.8.2 AEAD seal & open + tamper zeroization + error cases
private def rfcSealExp : List UInt8 :=
  rfc8439_aead_expected_ct ++ rfc8439_aead_expected_tag

#guard checkSuiteFlatOk "hare_aead_seal" 100000
  [(0x1000#64, zBytes 130), (0x2000#64, rfc8439_aead_key), (0x3000#64, rfc8439_aead_nonce),
   (0x4000#64, rfc8439_aead_aad), (0x5000#64, rfc8439_aead_plaintext),
   (0x6000#64, zBytes 246)]
  fun m' => memReadBytes m' 0x1000#64 130 == rfcSealExp &&
    memReadBytes m' 0x6000#64 246 == List.replicate 246 0

#guard checkSuiteFlatOk "hare_aead_open" 100000
  [(0x1000#64, zBytes 114), (0x2000#64, rfc8439_aead_key), (0x3000#64, rfc8439_aead_nonce),
   (0x4000#64, rfc8439_aead_aad), (0x5000#64, rfcSealExp), (0x6000#64, zBytes 246)]
  fun m' => memReadBytes m' 0x1000#64 114 == rfc8439_aead_plaintext &&
    memReadBytes m' 0x6000#64 246 == List.replicate 246 0

#guard checkSuiteFlatErr "hare_aead_open" 100000
  [(0x1000#64, zBytes 114), (0x2000#64, rfc8439_aead_key), (0x3000#64, rfc8439_aead_nonce),
   (0x4000#64, rfc8439_aead_aad), (0x5000#64, rfcSealExp.set 114 0xff),
   (0x6000#64, zBytes 246)] errAuthFailed
  fun m' => memReadBytes m' 0x1000#64 114 == List.replicate 114 0 &&
    memReadBytes m' 0x6000#64 246 == List.replicate 246 0

-- Multi-primitive composition: `hare_seed_aead_seal` / `hare_seed_aead_open` (SHA-256 + AEAD)
private def seedDemo : List UInt8 := vecAbcMsg
private def seedPt : List UInt8 := asciiBytes "hare-std-3 verified crypto"
private def seedCtExp : List UInt8 :=
  aeadSealCombined vecAbcExpected rfc8439_aead_nonce rfc8439_aead_aad seedPt

#guard checkSuiteFlatOk "hare_seed_aead_seal" 100000
  [(0x1000#64, zBytes (seedPt.length + 16)), (0x2000#64, seedDemo),
   (0x3000#64, rfc8439_aead_nonce), (0x4000#64, rfc8439_aead_aad),
   (0x5000#64, seedPt), (0x6000#64, zBytes 240)]
  fun m' => memReadBytes m' 0x1000#64 seedCtExp.length == seedCtExp &&
    memReadBytes m' 0x6000#64 240 == List.replicate 236 0 ++ List.replicate 4 0xa5

#guard checkSuiteFlatOk "hare_seed_aead_open" 100000
  [(0x1000#64, zBytes seedPt.length), (0x2000#64, seedDemo),
   (0x3000#64, rfc8439_aead_nonce), (0x4000#64, rfc8439_aead_aad),
   (0x5000#64, seedCtExp), (0x6000#64, zBytes 236)]
  fun m' => memReadBytes m' 0x1000#64 seedPt.length == seedPt &&
    memReadBytes m' 0x6000#64 236 == List.replicate 236 0

#guard checkSuiteFlatErr "hare_seed_aead_open" 100000
  [(0x1000#64, zBytes seedPt.length), (0x2000#64, seedDemo),
   (0x3000#64, rfc8439_aead_nonce), (0x4000#64, rfc8439_aead_aad),
   (0x5000#64, seedCtExp.set 0 (seedCtExp[0]! ^^^ 1)),
   (0x6000#64, zBytes 240)] errAuthFailed
  fun m' => memReadBytes m' 0x1000#64 seedPt.length == List.replicate seedPt.length 0 &&
    memReadBytes m' 0x6000#64 240 == List.replicate 236 0 ++ List.replicate 4 0xa5

-- RFC 8032 §7.1 `hare_ed25519_scalar_reduce` KAT + error boundaries on `hare_ed25519_*`
#guard checkSuiteFlatOk "hare_ed25519_scalar_reduce" 50000
  [(0x1000#64, zBytes 32), (0x2000#64, rfc8032_tv1_r_hash)]
  fun m' => memReadBytes m' 0x1000#64 32 == rfc8032_tv1_r_modL

#guard checkSuiteFlatErr "hare_ed25519_pubkey" 1000
  [(0x1000#64, zBytes 32), (0x2000#64, zBytes 31)] errInvalidLen
#guard checkSuiteFlatErr "hare_ed25519_scalar_reduce" 1000
  [(0x1000#64, zBytes 32), (0x2000#64, zBytes 63)] errInvalidLen

/-! ## 3. Verified `FastInterp` (`VerifiedMod.ofCompile` + `.fuse` + `.pack64` + `VM.runSafe`) -/

private theorem findFn_some_mem :
    ∀ {fns : List Fn} {sym : Sym} {fn : Fn}, fns.find? (·.name == sym) = some fn → fn ∈ fns
  | [], _, _, h => by cases h
  | f :: rest, sym, fn, h => by
    dsimp only [List.find?] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (findFn_some_mem h)

private theorem suite_mod_externs : hareCryptoSuiteUnit.mod.externs = [] := rfl

private theorem cryptoC_in_suite_env :
    ∀ {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost},
      (f, as, bs) ∈ cryptoCMod.sigs →
      cryptoCEnv f as bs xs m Q X → hareCryptoSuiteUnit.env f as bs xs m Q X :=
  fun hf hC => Or.inl ⟨List.mem_append_left _ hf, hC⟩

private theorem edPub_specAt (fn : Fn) (hfn : fn ∈ hareCryptoSuiteUnit.mod.fns)
    (hnm : fn.name = "ed25519_derive_pubkey_bytes")
    (hsig : fn.as = [i64, i64, i64, i64, i64, i64] ∧ fn.rs = [i64]) :
    FastInterp.SpecAt [i64, i64, i64, i64, i64, i64] hareCryptoSuiteUnit.env
      hareCryptoSuiteUnit.mod fn
      (fun args bs => ∃ bs1,
        bs = bs1 ++ List.replicate 32 0 ∧ bs1.length = 32 ∧
        args = (0#64, 32#64, 0#64, 0#64, 32#64, 32#64, ()))
      (fun _ bs rc m' => ∃ bs1,
        bs = bs1 ++ List.replicate 32 0 ∧ rc = 1#64 ∧
        m'.loadBytes 32#64 32 = some (edDerivePubkeySpec bs1)) := by
  cases fn with
  | mk nm as rs body =>
    rcases hsig with ⟨rfl, rfl⟩
    refine ⟨⟨rfl, rfl⟩, fun args bs hPre hfit => ?_⟩
    rcases hPre with ⟨bs1, hbs, hbs1L, hargs⟩
    subst hbs hargs
    have hm : (Eq (bs1.At 0#64) ⋆ Eq (([] : List UInt8).At 0#64) ⋆
        Eq ((List.replicate 32 (0 : UInt8)).At 32#64) ⋆ emp)
        ((bs1 ++ List.replicate 32 0).At 0#64) := by
      have h1 := Mem.At_append_sep bs1 (List.replicate 32 0) 0#64 (by simp [hbs1L])
      rw [hbs1L, show (0#64 : BitVec 64) + BitVec.ofNat 64 32 = 32#64 from by decide] at h1
      rw [list_At_nil_eq_empty, eq_empty_eq_emp]
      have h0 : Eq ((bs1 ++ List.replicate 32 0).At 0#64)
          ((bs1 ++ List.replicate 32 0).At 0#64) := rfl
      rw [h1] at h0
      sep_ac h0
    have hcmem : (nm, [i64, i64, i64, i64, i64, i64], [i64]) ∈ cryptoCMod.sigs := by
      dsimp at hnm; rw [hnm]; decide
    have hmemS : (nm, [i64, i64, i64, i64, i64, i64], [i64]) ∈ hareCryptoSuiteUnit.mod.sigs :=
      List.mem_append_left _ (List.mem_map_of_mem hfn)
    refine hareCryptoSuiteUnit.modOk.ofModule.wp_mem hfn ⟨hmemS, ?_⟩
    refine cryptoC_in_suite_env hcmem ?_
    dsimp at hnm; rw [hnm]
    refine Or.inr ⟨by dsimp [Fn.sig]; decide, Or.inr ⟨by dsimp [Fn.sig]; decide, ?_⟩⟩
    refine ⟨bs1, [], List.replicate 32 0, emp,
      by rw [hbs1L]; unfold Native.maxNativeArenaBytes; decide,
      by simp,
      by unfold Native.maxNativeArenaBytes; decide,
      trivial, by sep_ac hm,
      by simp [hbs1L], rfl, by rfl, fun rc outBs m' hlen' _ hiff hok _ hm' => ?_⟩
    have h1 : rc = 1#64 := hiff.mpr ⟨hbs1L, by simp, trivial⟩
    have hout := hok h1
    have hm'' : (Eq (outBs.At 32#64) ⋆ (Eq (bs1.At 0#64) ⋆ Eq (([] : List UInt8).At 0#64) ⋆ emp))
        m' := by sep_ac hm'
    have hload := loadBytes_sep_At (by rw [hlen']; decide) hm''
    rw [hlen', hout] at hload
    exact ⟨bs1, rfl, h1, hload⟩

private theorem aeadSeal_specAt (fn : Fn) (hfn : fn ∈ hareCryptoSuiteUnit.mod.fns)
    (hnm : fn.name = "aead_chacha20_poly1305_seal")
    (hsig : fn.as = [i64, i64, i64, i64, i64, i64] ∧ fn.rs = [i64]) :
    FastInterp.SpecAt [i64, i64, i64, i64, i64, i64] hareCryptoSuiteUnit.env
      hareCryptoSuiteUnit.mod fn
      (fun args bs => ∃ ws0 knBs aadBs ptBs : List UInt8,
        ws0.length = ptBs.length + 88 ∧ knBs.length = 44 ∧ ptBs.length ≤ aeadMaxPtLen ∧
        bs = ws0 ++ knBs ++ aadBs ++ ptBs ∧
        args = (0#64, BitVec.ofNat 64 ws0.length, BitVec.ofNat 64 (ws0.length + 44),
          BitVec.ofNat 64 aadBs.length, BitVec.ofNat 64 (ws0.length + 44 + aadBs.length),
          BitVec.ofNat 64 ptBs.length, ()))
      (fun _ bs rc m' => ∃ ws0 knBs aadBs ptBs : List UInt8,
        ws0.length = ptBs.length + 88 ∧ knBs.length = 44 ∧ bs = ws0 ++ knBs ++ aadBs ++ ptBs ∧
        rc = 1#64 ∧ m'.loadBytes 0#64 (ptBs.length + 16) =
          some (aeadSealCombined (knBs.take 32) (knBs.drop 32) aadBs ptBs)) := by
  cases fn with
  | mk nm as rs body =>
    rcases hsig with ⟨rfl, rfl⟩
    refine ⟨⟨rfl, rfl⟩, fun _ _ hPre hfit => ?_⟩
    rcases hPre with ⟨ws0, knBs, aadBs, ptBs, hwsL, hknL, hptLe, hbs, hargs⟩
    subst hbs hargs
    have haadLt : aadBs.length < 2 ^ 64 := by simp at hfit; omega
    have hpt88 : ptBs.length + 88 ≤ 2 ^ 64 := by simp at hfit; omega
    have hm : (Eq (ws0.At 0#64) ⋆ Eq (knBs.At (BitVec.ofNat 64 ws0.length)) ⋆
        Eq (aadBs.At (BitVec.ofNat 64 (ws0.length + 44))) ⋆
        Eq (ptBs.At (BitVec.ofNat 64 (ws0.length + 44 + aadBs.length))) ⋆ emp)
        ((ws0 ++ knBs ++ aadBs ++ ptBs).At 0#64) := by
      have hL : (ws0 ++ knBs ++ aadBs ++ ptBs).length < 2 ^ 64 := by simpa using hfit
      have h1 := Mem.At_append_sep (ws0 ++ knBs ++ aadBs) ptBs 0#64 (by simp at hL ⊢; omega)
      have h2 := Mem.At_append_sep (ws0 ++ knBs) aadBs 0#64 (by simp at hL ⊢; omega)
      have h3 := Mem.At_append_sep ws0 knBs 0#64 (by simp at hL ⊢; omega)
      simp only [List.length_append, BitVec.zero_add, hknL] at h1 h2 h3
      rw [h2, h3] at h1
      have h0 : Eq ((ws0 ++ knBs ++ aadBs ++ ptBs).At 0#64)
          ((ws0 ++ knBs ++ aadBs ++ ptBs).At 0#64) := rfl
      rw [h1] at h0
      sep_ac h0
    have hcmem : (nm, [i64, i64, i64, i64, i64, i64], [i64]) ∈ cryptoCMod.sigs := by
      dsimp at hnm; rw [hnm]; decide
    have hmemS : (nm, [i64, i64, i64, i64, i64, i64], [i64]) ∈ hareCryptoSuiteUnit.mod.sigs :=
      List.mem_append_left _ (List.mem_map_of_mem hfn)
    refine hareCryptoSuiteUnit.modOk.ofModule.wp_mem hfn ⟨hmemS, ?_⟩
    refine cryptoC_in_suite_env hcmem ?_
    dsimp at hnm; rw [hnm]
    refine Or.inl ⟨by dsimp [Fn.sig]; decide, Or.inr ⟨by dsimp [Fn.sig]; decide, ?_⟩⟩
    refine Or.inr ⟨ws0, knBs, aadBs, ptBs, emp, hwsL, hknL, haadLt, hptLe, hpt88, rfl, rfl, hm,
      fun m' hm' => ?_⟩
    refine ⟨ws0, knBs, aadBs, ptBs, hwsL, hknL, rfl, rfl, ?_⟩
    have hsep := Mem.At_append_sep (aeadSealCombined (knBs.take 32) (knBs.drop 32) aadBs ptBs)
      (List.replicate 72 0) 0#64 (by
        rw [aeadSealCombined_length, List.length_replicate]; omega)
    rw [hsep, BitVec.zero_add] at hm'
    repeat rw [sep_assoc] at hm'
    rw [show ptBs.length + 16 = (aeadSealCombined (knBs.take 32) (knBs.drop 32) aadBs ptBs).length
      by rw [aeadSealCombined_length]]
    exact loadBytes_sep_At (by rw [aeadSealCombined_length]; omega) hm'

private theorem ba_toList (xs : List UInt8) : (ByteArray.mk xs.toArray).data.toList = xs := by
  simp

private def baZero (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

private def avmCheckOk (P : FastInterp.Prog) (sym : Sym) (reqMem : Mem 64)
    (reqAddr : BitVec 64 := 0x100#64) (fuel : Nat := 1000000)
    (checks : Mem 64 → Bool := fun _ => true) : Bool :=
  match FastInterp.AVM.run P fuel
      (FastInterp.AVM.init P sym (FastInterp.encTup (ts := [i64]) (reqAddr, ())) reqMem) with
  | .done [1, 0] m' => checks m'
  | _ => false

private def runSuiteFastChecks : Bool :=
  match hc : FastInterp.compile hareCryptoSuiteUnit.mod with
  | .error _ => false
  | .ok _ =>
    let VM0 := FastInterp.VerifiedMod.ofCompile hc
    let VM := VM0.fuse
    let pp := VM.pack64
    let edOk :=
      match hEd : hareCryptoSuiteUnit.mod.fns.find? (·.name == "ed25519_derive_pubkey_bytes") with
      | none => false
      | some fnEd =>
        if hSigEd : fnEd.as = [i64, i64, i64, i64, i64, i64] ∧ fnEd.rs = [i64] then
          let V := VM.entry hareCryptoSuiteUnit.modOk suite_mod_externs
            (findFn_some_mem hEd) (edPub_specAt fnEd (findFn_some_mem hEd)
              (by simpa using List.find?_some hEd) hSigEd)
          let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
            (0#64, 32#64, 0#64, 0#64, 32#64, 32#64, ())
          let checkVec (h32 pk : List UInt8) : Bool :=
            if hLen : h32.length = 32 then
              let bs := h32 ++ List.replicate 32 0
              let mem0 : ByteArray := ⟨bs.toArray⟩
              if hFit : mem0.size < USize.size then
                FastInterp.runVerifiedPackedWith V pp args mem0
                  ⟨h32, ba_toList bs, hLen, rfl⟩ hFit fun rc mem' =>
                  rc == 1 && (mem'.data.toList.drop 32).take 32 == pk
              else false
            else false
          checkVec rfc8032_tv1_h32 rfc8032_tv1_pk &&
          checkVec rfc8032_tv2_h32 rfc8032_tv2_pk &&
          checkVec rfc8032_tv3_h32 rfc8032_tv3_pk
        else false
    let sealOk :=
      match hS : hareCryptoSuiteUnit.mod.fns.find? (·.name == "aead_chacha20_poly1305_seal") with
      | none => false
      | some fnS =>
        if hSigS : fnS.as = [i64, i64, i64, i64, i64, i64] ∧ fnS.rs = [i64] then
          let V := VM.entry hareCryptoSuiteUnit.modOk suite_mod_externs
            (findFn_some_mem hS) (aeadSeal_specAt fnS (findFn_some_mem hS)
              (by simpa using List.find?_some hS) hSigS)
          let kn := rfc8439_aead_key ++ rfc8439_aead_nonce
          let wsLen := rfc8439_aead_plaintext.length + 88
          let bs := List.replicate wsLen 0 ++ kn ++ rfc8439_aead_aad ++ rfc8439_aead_plaintext
          let mem0 : ByteArray := ⟨bs.toArray⟩
          let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
            (0#64, BitVec.ofNat 64 wsLen, BitVec.ofNat 64 (wsLen + 44),
             BitVec.ofNat 64 rfc8439_aead_aad.length,
             BitVec.ofNat 64 (wsLen + 44 + rfc8439_aead_aad.length),
             BitVec.ofNat 64 rfc8439_aead_plaintext.length, ())
          have hptLen : rfc8439_aead_plaintext.length = 114 := by decide
          have hptMax : rfc8439_aead_plaintext.length ≤ aeadMaxPtLen := by
            rw [hptLen]; unfold aeadMaxPtLen; omega
          if hFit : mem0.size < USize.size then
            FastInterp.runVerifiedPackedWith V pp args mem0
              ⟨List.replicate wsLen 0, kn, rfc8439_aead_aad, rfc8439_aead_plaintext,
                by simp [wsLen], by decide, hptMax, ba_toList bs, by simp [args, wsLen]⟩ hFit
              fun rc mem' => rc == 1 && (mem'.data.toList).take 130 == rfcSealExp
          else false
        else false
    let hareAvmOk :=
      avmCheckOk VM.P "hare_sha256"
        (setupReqMem [(0x1000#64, zBytes 32), (0x2000#64, vecAbcMsg), (0x3000#64, zBytes 192)])
        (checks := fun m' => memReadBytes m' 0x1000#64 32 == vecAbcExpected &&
          memReadBytes m' 0x3000#64 192 == List.replicate 192 0) &&
      avmCheckOk VM.P "hare_poly1305"
        (setupReqMem [(0x1000#64, zBytes 16), (0x2000#64, rfc8439_poly1305_key),
          (0x3000#64, rfc8439_poly1305_msg), (0x4000#64, zBytes 56)])
        (checks := fun m' =>
          memReadBytes m' 0x1000#64 16 == rfc8439_poly1305_expected_tag &&
          memReadBytes m' 0x4000#64 56 == List.replicate 56 0) &&
      avmCheckOk VM.P "hare_seed_aead_seal"
        (setupReqMem [(0x1000#64, zBytes (seedPt.length + 16)), (0x2000#64, seedDemo),
          (0x3000#64, rfc8439_aead_nonce), (0x4000#64, rfc8439_aead_aad),
          (0x5000#64, seedPt), (0x6000#64, zBytes 240)])
        (checks := fun m' =>
          memReadBytes m' 0x1000#64 seedCtExp.length == seedCtExp &&
          memReadBytes m' 0x6000#64 240 == List.replicate 236 0 ++ List.replicate 4 0xa5) &&
      avmCheckOk VM.P "hare_seed_aead_open"
        (setupReqMem [(0x1000#64, zBytes seedPt.length), (0x2000#64, seedDemo),
          (0x3000#64, rfc8439_aead_nonce), (0x4000#64, rfc8439_aead_aad),
          (0x5000#64, seedCtExp), (0x6000#64, zBytes 236)])
        (checks := fun m' =>
          memReadBytes m' 0x1000#64 seedPt.length == seedPt &&
          memReadBytes m' 0x6000#64 236 == List.replicate 236 0)
    edOk && sealOk && hareAvmOk

#guard runSuiteFastChecks

private theorem suite_interp_implies_fused_avm {P P' : FastInterp.Prog}
    (hc : FastInterp.compile hareCryptoSuiteUnit.mod = .ok P)
    (hf : P' = FastInterp.fuse P) (g : Fn) (hg : g ∈ hareCryptoSuiteUnit.mod.fns)
    (fuel : Nat) (args : Tup Val g.as) (m m' : Mem 64) (res : Tup Val g.rs)
    (hrun : interpFn hareCryptoSuiteUnit.mod fuel g args m = .ok res m') :
    ∃ steps, FastInterp.AVM.run P' steps
      (FastInterp.AVM.init P' g.name (FastInterp.encTup args) m) =
      .done (FastInterp.encTup res) m' :=
  let VM := (FastInterp.VerifiedMod.ofCompile hc).fuseWith P' hf
  VM.hMod.compileSound hg hrun

/-! ## 4. `PrintC` (`ppTModule`, `ppTHeader`) + C99 `clang` ASan/UBSan Host Execution -/

#guard (PrintC.ppTModule hareCryptoSuiteUnit.mod).isOk &&
  (PrintC.ppTHeader hareCryptoSuiteUnit.mod).isOk

meta section
open Lean Meta

private def findClang : MetaM String := do
  let probeDir : System.FilePath := "/tmp/hare_std3_cc_probe"
  IO.FS.createDirAll probeDir
  try
    let probeC := probeDir / "probe.c"
    let probeBin := probeDir / "probe"
    IO.FS.writeFile probeC "#include <limits.h>\nint main(void) { return 0; }\n"
    for cc in ["clang", "/usr/bin/gcc", "gcc", "cc"] do
      let ok ← try
        let out ← IO.Process.output {
          cmd := cc
          args := #[
            "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
            "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
            probeC.toString, "-o", probeBin.toString
          ]
        }
        pure (out.exitCode == 0)
      catch _ => pure false
      if ok then return cc
  finally
    try IO.FS.removeDirAll probeDir catch _ => pure ()
  throwError "no working ASan+UBSan C compiler found (tried clang, /usr/bin/gcc, gcc, cc)"

private def ppHexC (bs : List UInt8) : String :=
  let s := bs.map fun b =>
    let n := b.toNat
    let d0 := n / 16
    let d1 := n % 16
    let ch (d : Nat) := Char.ofNat (if d < 10 then '0'.toNat + d else 'a'.toNat + (d - 10))
    s!"0x{ch d0}{ch d1}"
  "{" ++ String.intercalate ", " s ++ "}"

private def suiteHarnessC : String :=
  let nl := "\n"
  let vecAbcHex := ppHexC vecAbcExpected
  let vec448Hex := ppHexC vec448Expected
  let polyTagHex := ppHexC rfc8439_poly1305_expected_tag
  let rfcCtHex := ppHexC rfc8439_aead_expected_ct
  let rfcTagHex := ppHexC rfc8439_aead_expected_tag
  let tv1H := ppHexC rfc8032_tv1_h32
  let tv1Pk := ppHexC rfc8032_tv1_pk
  let tv2H := ppHexC rfc8032_tv2_h32
  let tv2Pk := ppHexC rfc8032_tv2_pk
  let tv3H := ppHexC rfc8032_tv3_h32
  let tv3Pk := ppHexC rfc8032_tv3_pk
  let tv1RH := ppHexC rfc8032_tv1_r_hash
  let tv1RL := ppHexC rfc8032_tv1_r_modL
  String.join
    [ "#include <stdio.h>" ++ nl
    , "#include <stdlib.h>" ++ nl
    , "#include <string.h>" ++ nl
    , "#include \"crypto_suite.h\"" ++ nl ++ nl
    , "typedef struct { const uint8_t *data; uint64_t len; uint64_t cap; } hslice_t;" ++ nl
    , "typedef struct { hslice_t out, msg, work; } sha_req_t;" ++ nl
    , "typedef struct { hslice_t tag, key, msg, work; } poly_req_t;" ++ nl
    , "typedef struct { hslice_t out, key, nonce, aad, data, work; } cry_req_t;" ++ nl
    , "typedef struct { hslice_t out, in; } ed_req_t;" ++ nl
    , "static int all_zero(const uint8_t *p, size_t n) {" ++ nl
    , "  for (size_t i = 0; i < n; i++) if (p[i] != 0) return 0;" ++ nl
    , "  return 1;" ++ nl
    , "}" ++ nl
    , "static int check_ed_pub(const uint8_t *h32, const uint8_t *exp_pk) {" ++ nl
    , "  uint8_t out[32]; memset(out, 0xaa, sizeof(out));" ++ nl
    , "  ed_req_t r = { {out, 32, 32}, {h32, 32, 32} };" ++ nl
    , "  tqbe_ret_b_u8_t ret = hare_ed25519_pubkey((uint64_t)(uintptr_t)&r);" ++ nl
    , "  return ret._0 && ret._1 == 0 && memcmp(out, exp_pk, 32) == 0;" ++ nl
    , "}" ++ nl
    , "int main(void) {" ++ nl
    , "  const uint8_t exp_abc[32] = " ++ vecAbcHex ++ ";" ++ nl
    , "  const uint8_t exp_448[32] = " ++ vec448Hex ++ ";" ++ nl
    , "  const uint8_t poly_key[32] = " ++ ppHexC rfc8439_poly1305_key ++ ";" ++ nl
    , "  const uint8_t poly_msg[] = \"Cryptographic Forum Research Group\";" ++ nl
    , "  const uint8_t exp_poly[16] = " ++ polyTagHex ++ ";" ++ nl
    , "  const uint8_t aead_key[32] = " ++ ppHexC rfc8439_aead_key ++ ";" ++ nl
    , "  const uint8_t aead_non[12] = " ++ ppHexC rfc8439_aead_nonce ++ ";" ++ nl
    , "  const uint8_t aead_aad[12] = " ++ ppHexC rfc8439_aead_aad ++ ";" ++ nl
    , "  const uint8_t aead_pt[] = \"Ladies and Gentlemen of the class of '99: "
      ++ "If I could offer you only one tip for the future, sunscreen would be it.\";" ++ nl
    , "  const uint8_t exp_ct[114] = " ++ rfcCtHex ++ ";" ++ nl
    , "  const uint8_t exp_tag[16] = " ++ rfcTagHex ++ ";" ++ nl
    , "  const uint8_t tv1_h[32] = " ++ tv1H ++ ", tv1_pk[32] = " ++ tv1Pk ++ ";" ++ nl
    , "  const uint8_t tv2_h[32] = " ++ tv2H ++ ", tv2_pk[32] = " ++ tv2Pk ++ ";" ++ nl
    , "  const uint8_t tv3_h[32] = " ++ tv3H ++ ", tv3_pk[32] = " ++ tv3Pk ++ ";" ++ nl
    , "  const uint8_t tv1_rh[64] = " ++ tv1RH ++ ", tv1_rl[32] = " ++ tv1RL ++ ";" ++ nl
    , "  uint8_t out[256], pt_dec[256], ct_buf[256], work[512];" ++ nl
    , "  memset(out, 0x55, sizeof(out)); memset(work, 0xa5, sizeof(work));" ++ nl
    , "  sha_req_t sreq = { {out, 32, 32}, {(const uint8_t*)\"abc\", 3, 3}, {work, 192, 192} };"
      ++ nl
    , "  tqbe_ret_b_u8_t sr = hare_sha256((uint64_t)(uintptr_t)&sreq);" ++ nl
    , "  if (!sr._0 || sr._1 != 0 || memcmp(out, exp_abc, 32) != 0 || !all_zero(work, 192)) "
      ++ "return 1;" ++ nl
    , "  memset(work, 0xa5, sizeof(work)); memset(out, 0x77, 40);" ++ nl
    , "  sha_req_t preq = { {out, 40, 40}, {(const uint8_t*)aead_pt, 0, 0}, {work, 192, 192} };"
      ++ nl
    , "  (void)preq;" ++ nl
    , "  const char *m448 = \"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq\";" ++ nl
    , "  sha_req_t p448 = { {out, 40, 40}, {(const uint8_t*)m448, 56, 56}, {work, 192, 192} };"
      ++ nl
    , "  sr = hare_sha256_prefix((uint64_t)(uintptr_t)&p448);" ++ nl
    , "  if (!sr._0 || memcmp(out, exp_448, 32) != 0 || !all_zero(work, 192)) return 2;" ++ nl
    , "  for (size_t i = 32; i < 40; i++) if (out[i] != 0x77) return 3;" ++ nl
    , "  sha_req_t sbad = { {out, 31, 31}, {(const uint8_t*)\"abc\", 3, 3}, {work, 192, 192} };"
      ++ nl
    , "  sr = hare_sha256((uint64_t)(uintptr_t)&sbad);" ++ nl
    , "  if (sr._0 || sr._1 != 1) return 4;" ++ nl
    , "  memset(work, 0xa5, sizeof(work));" ++ nl
    , "  poly_req_t polyr = { {out, 16, 16}, {poly_key, 32, 32}, {poly_msg, 34, 34}, "
      ++ "{work, 56, 56} };" ++ nl
    , "  sr = hare_poly1305((uint64_t)(uintptr_t)&polyr);" ++ nl
    , "  if (!sr._0 || memcmp(out, exp_poly, 16) != 0 || !all_zero(work, 56)) return 5;" ++ nl
    , "  memset(work, 0xa5, sizeof(work));" ++ nl
    , "  cry_req_t sealr = { {ct_buf, 130, 130}, {aead_key, 32, 32}, {aead_non, 12, 12}, "
      ++ "{aead_aad, 12, 12}, {aead_pt, 114, 114}, {work, 246, 246} };" ++ nl
    , "  sr = hare_aead_seal((uint64_t)(uintptr_t)&sealr);" ++ nl
    , "  if (!sr._0 || memcmp(ct_buf, exp_ct, 114) != 0 || "
      ++ "memcmp(ct_buf + 114, exp_tag, 16) != 0 || !all_zero(work, 246)) return 6;" ++ nl
    , "  memset(work, 0xa5, sizeof(work)); memset(pt_dec, 0x33, sizeof(pt_dec));" ++ nl
    , "  cry_req_t openr = { {pt_dec, 114, 114}, {aead_key, 32, 32}, {aead_non, 12, 12}, "
      ++ "{aead_aad, 12, 12}, {ct_buf, 130, 130}, {work, 246, 246} };" ++ nl
    , "  sr = hare_aead_open((uint64_t)(uintptr_t)&openr);" ++ nl
    , "  if (!sr._0 || memcmp(pt_dec, aead_pt, 114) != 0 || !all_zero(work, 246)) return 7;" ++ nl
    , "  ct_buf[120] ^= 0x01;" ++ nl
    , "  sr = hare_aead_open((uint64_t)(uintptr_t)&openr);" ++ nl
    , "  if (sr._0 || sr._1 != 3 || !all_zero(pt_dec, 114) || !all_zero(work, 246)) return 8;"
      ++ nl
    , "  uint8_t sct1[64], sct2[64], spt[48], key_ref[32];" ++ nl
    , "  memset(work, 0xa5, sizeof(work));" ++ nl
    , "  sha_req_t kreq = { {key_ref, 32, 32}, {(const uint8_t*)\"seed\", 4, 4}, "
      ++ "{work, 192, 192} };" ++ nl
    , "  if (!hare_sha256((uint64_t)(uintptr_t)&kreq)._0) return 9;" ++ nl
    , "  cry_req_t sseal = { {sct1, 48, 48}, {(const uint8_t*)\"seed\", 4, 4}, "
      ++ "{aead_non, 12, 12}, {aead_aad, 12, 12}, {(const uint8_t*)aead_pt, 32, 32}, "
      ++ "{work, 236, 236} };" ++ nl
    , "  cry_req_t rseal = { {sct2, 48, 48}, {key_ref, 32, 32}, {aead_non, 12, 12}, "
      ++ "{aead_aad, 12, 12}, {(const uint8_t*)aead_pt, 32, 32}, {work, 164, 164} };" ++ nl
    , "  if (!hare_seed_aead_seal((uint64_t)(uintptr_t)&sseal)._0 || !all_zero(work, 236)) "
      ++ "return 10;" ++ nl
    , "  memset(work, 0xa5, sizeof(work));" ++ nl
    , "  if (!hare_aead_seal((uint64_t)(uintptr_t)&rseal)._0 || memcmp(sct1, sct2, 48) != 0) "
      ++ "return 11;" ++ nl
    , "  memset(work, 0xa5, sizeof(work));" ++ nl
    , "  cry_req_t sopen = { {spt, 32, 32}, {(const uint8_t*)\"seed\", 4, 4}, "
      ++ "{aead_non, 12, 12}, {aead_aad, 12, 12}, {sct1, 48, 48}, {work, 236, 236} };" ++ nl
    , "  if (!hare_seed_aead_open((uint64_t)(uintptr_t)&sopen)._0 || memcmp(spt, aead_pt, 32) "
      ++ "!= 0 || !all_zero(work, 236)) return 12;" ++ nl
    , "  if (!check_ed_pub(tv1_h, tv1_pk) || !check_ed_pub(tv2_h, tv2_pk) || "
      ++ "!check_ed_pub(tv3_h, tv3_pk)) return 13;" ++ nl
    , "  ed_req_t sred = { {out, 32, 32}, {tv1_rh, 64, 64} };" ++ nl
    , "  sr = hare_ed25519_scalar_reduce((uint64_t)(uintptr_t)&sred);" ++ nl
    , "  if (!sr._0 || memcmp(out, tv1_rl, 32) != 0) return 14;" ++ nl
    , "  return 0;" ++ nl
    , "}" ++ nl ]

#eval show MetaM Unit from do
  let cc ← findClang
  let .ok cSrc := PrintC.ppTModule hareCryptoSuiteUnit.mod
    | throwError "PrintC.ppTModule failed"
  let .ok hdrSrc := PrintC.ppTHeader hareCryptoSuiteUnit.mod
    | throwError "PrintC.ppTHeader failed"
  let hdrClean := hdrSrc ++ "\n"
  let hdrFixed := hdrClean
  let _ := hdrFixed
  let hdrWithName := hdrSrc
  let tmpDir : System.FilePath := "/tmp/hare_std3_crypto_test"
  IO.FS.createDirAll tmpDir
  try
    let hPath := tmpDir / "crypto_suite.h"
    let cPath := tmpDir / "crypto_suite.c"
    let mPath := tmpDir / "harness.c"
    let binPath := tmpDir / "test_bin"
    IO.FS.writeFile hPath hdrWithName
    IO.FS.writeFile cPath cSrc
    IO.FS.writeFile mPath suiteHarnessC
    let compOut ← IO.Process.output {
      cmd := cc
      args := #[
        "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
        "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
        "-ILeanQbe/T/Runtime",
        cPath.toString, mPath.toString, "-o", binPath.toString
      ]
    }
    if compOut.exitCode != 0 then
      throwError "clang ASan/UBSan compile failed:\n{compOut.stderr}\n{compOut.stdout}"
    let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
    if runOut.exitCode != 0 then
      throwError "ASan/UBSan test binary failed (rc={runOut.exitCode}):\n{runOut.stderr}"
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()

end

#assert_std3 LeanQbeTest.T.HareStd3CryptoTest.findFn_some_mem
#assert_std3 LeanQbeTest.T.HareStd3CryptoTest.suite_mod_externs
#assert_std3 LeanQbeTest.T.HareStd3CryptoTest.cryptoC_in_suite_env
#assert_std3 LeanQbeTest.T.HareStd3CryptoTest.edPub_specAt
#assert_std3 LeanQbeTest.T.HareStd3CryptoTest.aeadSeal_specAt
#assert_std3 LeanQbeTest.T.HareStd3CryptoTest.suite_interp_implies_fused_avm

end LeanQbeTest.T.HareStd3CryptoTest
