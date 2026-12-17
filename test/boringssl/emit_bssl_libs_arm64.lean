/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.MainGen
import LeanQbe.T.Spill
import LeanQbe.T.Arm64.TargLegal
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Asm.EmitElf
import LeanQbe.T.Frontend.C0.RodataModule
import LeanQbe.T.Examples.BoringSsl.Src.FullM7

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Asm LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Full
open LeanQbe.T.Examples.BoringSsl.Src.FullM7

/-- Compatibility shim for cached `Spill.ir`/`Rega.ir` built before `Target.lean` replaced
`deriving DecidableEq` on `VariantHint` with `VariantHint.decEq` (safe to remove after rebuilding
`LeanQbe.T.Spill` and `LeanQbe.T.Rega`). -/
def LeanQbe.T.instDecidableEqVariantHint.decEq (a b : VariantHint) : Decidable (a = b) :=
  VariantHint.decEq a b

private inductive EmitMode where
  | full
  | crypto
  | ssl
  deriving BEq

private structure CliConfig where
  mode : EmitMode := .full
  outPath : Option String := none

private def EmitMode.tag : EmitMode → String
  | .full => "full"
  | .crypto => "crypto"
  | .ssl => "ssl"

private def parseMode (s : String) : Except String EmitMode :=
  match s.toLower with
  | "full" => .ok .full
  | "crypto" => .ok .crypto
  | "ssl" => .ok .ssl
  | other => .error s!"unsupported --mode '{other}' (expected full|crypto|ssl)"

private def parseArgs (args : List String) (cfg : CliConfig := {}) : Except String CliConfig :=
  match args with
  | [] => .ok cfg
  | a :: rest =>
    if a == "--mode" then
      match rest with
      | v :: tail => do parseArgs tail { cfg with mode := ← parseMode v }
      | [] => .error "missing value after --mode"
    else if a.startsWith "--mode=" then
      do parseArgs rest { cfg with mode := ← parseMode (a.drop 7).toString }
    else if a == "--out" then
      match rest with
      | v :: tail => parseArgs tail { cfg with outPath := some v }
      | [] => .error "missing value after --out"
    else if a.startsWith "--out=" then
      parseArgs rest { cfg with outPath := some (a.drop 6).toString }
    else if a == "--arch=arm64" || a == "--arch=aarch64" then
      parseArgs rest cfg
    else if a == "--arch" then
      match rest with
      | v :: tail =>
        if v.toLower == "arm64" || v.toLower == "aarch64" then
          parseArgs tail cfg
        else
          .error s!"emit_bssl_libs_arm64 only targets arm64 (got '{v}')"
      | [] => .error "missing value after --arch"
    else if a.startsWith "-" then
      .error s!"unknown flag '{a}'"
    else
      parseArgs rest { cfg with outPath := some a }

/-! ## Strict Crypto / SSL Archive Partition (`bsslTls13M7Mod`: `644` Fns) -/

private def bsslCryptoM7Fns : List Fn :=
  bsslM7CryptoBaseFns ++
  bssl_lc_core_fns ++
  Crypto.Fipsmodule.Digest.Digests.bssl_digests_fns ++
  [ Crypto.Fipsmodule.Cipher.EAes.aead_key_init
  , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes128_init
  , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes256_init
  , Crypto.Cipher.EChaCha20Poly1305.bssl_aead_chacha_init
  , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_cleanup
  , Crypto.Fipsmodule.Cipher.EAes.fill_cfg_words
  , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes128_sealv
  , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes128_openv
  , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes256_sealv
  , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes256_openv
  , Crypto.Cipher.EChaCha20Poly1305.bssl_aead_chacha_sealv
  , Crypto.Cipher.EChaCha20Poly1305.bssl_aead_chacha_openv
  , Crypto.Fipsmodule.Cipher.EAes.bssl_evp_aead_aes128_gcm
  , Crypto.Fipsmodule.Cipher.EAes.bssl_evp_aead_aes256_gcm
  , Crypto.Cipher.EChaCha20Poly1305.bssl_evp_aead_chacha20_poly1305 ] ++
  Crypto.Bio.BioMem.bssl_bio_mem_fns ++
  Crypto.Curve25519.Curve25519.bssl_curve25519_fns ++
  Crypto.Fipsmodule.Ecdsa.Ecdsa.bssl_ecdsa_fns ++
  [Ssl.Tls13M7Adapters.bssl_ecdsa_p256_verify_raw, Ssl.SslX509.hs_read_u16] ++
  Crypto.X509.WebPki.bssl_webpki_fns ++
  bsslM7X509LegacyFns ++
  Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_fns ++
  Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem_fns ++
  Crypto.Fipsmodule.Rsa.RsaPss.bssl_rsa_pss_fns

private def bsslCryptoM7Rodata : List RodataDef :=
  LeanQbe.T.Examples.Crypto.Sha384.boringSha384Mod.rodata ++
  bssl_lc_core_rodata ++
  Crypto.Fipsmodule.Digest.Digests.bssl_digests_rodata ++
  Crypto.Fipsmodule.Cipher.EAes.bssl_e_aes_rodata ++
  Crypto.Cipher.EChaCha20Poly1305.bssl_e_chacha_rodata ++
  Crypto.Bio.BioMem.bssl_bio_mem_rodata ++
  bssl_asym_rodata ++
  Crypto.Fipsmodule.Ecdsa.Ecdsa.bssl_ecdsa_rodata ++
  bsslM7WebPkiRodataDedup ++
  Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_rodata ++
  Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem_rodata ++
  Crypto.Fipsmodule.Rsa.RsaPss.bssl_rsa_pss_rodata

private def bsslSslM7Fns : List Fn :=
  Ssl.Tls13Enc.bssl_hkdf_label_fns ++
  Ssl.SslTranscript.bssl_ssl_transcript_fns ++
  bssl_rec_fns ++
  Ssl.TlsRecordM7b.bssl_tls_record_m7b_fns ++
  bssl_hs_prim_fns ++
  bssl_hs_enc_fns ++
  bsslM7HsFsmRestFns ++
  bssl_wire_fns ++
  bssl_srv_ch_fns ++
  bssl_srv_flight_fns ++
  bssl_srv_fsm_fns ++
  bsslM7CapAdapterFns ++
  Ssl.SslLib.bssl_ssl_lib_fns ++
  Ssl.BioSsl.bssl_bio_ssl_fns ++
  Ssl.Tls13PskMtls.bssl_psk_mtls_all_fns

private def bsslSslM7Rodata : List RodataDef :=
  Ssl.Tls13Enc.bssl_hkdf_label_rodata ++
  Ssl.SslTranscript.bssl_ssl_transcript_rodata ++
  bssl_rec_rodata ++
  bssl_hs_prim_rodata ++
  bssl_hs_enc_rodata ++
  bssl_hs_fsm_rodata ++
  bssl_wire_rodata ++
  bssl_srv_ch_rodata ++
  bssl_srv_flight_rodata ++
  bssl_srv_fsm_rodata ++
  Ssl.BioSsl.bssl_bio_ssl_rodata ++
  Ssl.SslLib.bssl_ssl_lib_rodata ++
  Ssl.Tls13PskMtls.bssl_psk_mtls_all_rodata ++
  Ssl.Tls13M7Adapters.bssl_m7_adapters_rodata

private def selectModule (mode : EmitMode) : Module × List (SigEntry × Nat) × List Sym :=
  let fullMod : Module := bsslTls13M7Mod
  let cryptoMod : Module := ⟨bsslCryptoM7Fns, [], [], bsslCryptoM7Rodata⟩
  let sslMod : Module := ⟨bsslSslM7Fns, [], [], bsslSslM7Rodata⟩
  let allFnSyms : List Sym := fullMod.fns.map Fn.name
  match mode with
  | .full => (fullMod, [], allFnSyms)
  | .crypto => (cryptoMod, [], cryptoMod.fns.map Fn.name)
  | .ssl => (sslMod, cryptoMod.fns.map (fun f => (f.sig, 0)), allFnSyms)

def main (args : List String) : IO Unit := do
  let cfg ← match parseArgs args with
    | .ok c => pure c
    | .error e => throw <| IO.userError e
  let outPath := cfg.outPath.getD s!"bssl_{cfg.mode.tag}_arm64.o"
  let (mod, extIn, fnAddrSyms) := selectModule cfg.mode
  let ctx := CompileCtx.roInd [] mod.roNames fnAddrSyms 8192
  let hints := mod.fns.map fun f =>
    if f.name == "aes_encrypt_4blocks_rounds" then Spill.hints armIsa f [] .legacy
    else Spill.hints armIsa f []
  match compileModuleGenDirectAux ctx armIsa armIsa.frame.raBytes extIn [] 0 mod.fns hints with
  | .error e =>
      throw <| IO.userError s!"compileModuleGenDirectAux (arm64/{cfg.mode.tag}) failed: {e}"
  | .ok (code, bounds) =>
      let exports := mod.fns.map Fn.name
      match Arm64.AsmV2.lowerDirectives exports code false false with
      | .error e =>
          throw <| IO.userError s!"Arm64.AsmV2.lowerDirectives failed: {e}"
      | .ok lm =>
          let mapSyms := Arm64.AsmV2.buildMapSyms lm.blob
          let inp? :=
            if lm.blob.codeEnd == lm.blob.bytes.size then
              rodataDefsToElf64Input mod.rodata .aarch64 lm.blob.bytes lm.labels lm.relocs
                mapSyms 16 none
            else
              mkElf64InputPartitionedRodata .aarch64 lm.blob.bytes 16 lm.blob.codeEnd lm.labels
                lm.relocs mod.rodata mapSyms none
          match inp? with
          | .error e =>
              throw <| IO.userError s!"rodataDefsToElf64Input failed: {e}"
          | .ok inp =>
              match serializeElf64 inp with
              | .error e =>
                  throw <| IO.userError s!"serializeElf64 failed: {e}"
              | .ok bytes =>
                  let peak := bounds.foldl (fun acc (_, b) => max acc b) 0
                  IO.FS.writeBinFile outPath bytes
                  let hdr := s!"emit_bssl_libs [arm64/{cfg.mode.tag}]: {mod.fns.length} fns"
                  let tail := s!"{mod.rodata.length} rodata defs, peak_bound={peak}B"
                  IO.println s!"{hdr}, {tail}, wrote {bytes.size} bytes to {outPath}"
