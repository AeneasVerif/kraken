/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.BoringSslTls13DualCommon
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbeTest.T.BoringSslTls13DualCommon
meta import LeanQbe.T.Examples.Crypto.CbsCbb.Cert
meta import LeanQbe.T.Examples.Crypto.AesGcm.Cert
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# SysV x86-64 `byteSem` (`ChaCha20-Poly1305`) & All-8-Unit Live Native ELF64 Execution
(`BoringSslTls13X64Test`)

Strictly x86-64 arch-isolated leaf test (`0` `Arm64` imports, `0` `public import`, `<= std3`)
instantiating `BoringSslTls13DualCommon` (`ChaCha20-Poly1305` record layer) plus live SysV x86-64
ELF64 `.o` + `cc` host execution across all 8 BSSL-M2 units.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13X64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native
open LeanQbeTest.T.BoringSslTls13DualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "BoringSslTls13X64Test"
end

/-! ## 1. `ChaCha20-Poly1305` Record Layer (`tls13RecordChaChaX64Real`) -/

open scoped LeanQbe.T in
linked_seg_cert! tls13RecordChaChaX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean tls13RecordChaChaUnit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

qbe_realize tls13RecordChaChaUnit
  exports ["tls13_record_seal_chacha20", "tls13_record_open_chacha20"]
  (name := tls13RecordChaChaX64) (cert := tls13RecordChaChaX64Cert) (imageShards := 4)

private theorem tls13RecordSealChaCha20_x64_sound :
    Tls13RecordSealSoundProp .chacha20Poly1305Sha256 tls13RecordChaChaX64Real :=
  tls13RecordSeal_sound_of .chacha20Poly1305Sha256 tls13RecordChaChaX64Real rfl

private theorem tls13RecordOpenChaCha20_x64_sound :
    Tls13RecordOpenSoundProp .chacha20Poly1305Sha256 tls13RecordChaChaX64Real :=
  tls13RecordOpen_sound_of .chacha20Poly1305Sha256 tls13RecordChaChaX64Real rfl

private theorem tls13RecordChaCha20_x64_roundtrip :
    Tls13RecordRoundtripProp .chacha20Poly1305Sha256 tls13RecordChaChaX64Real :=
  tls13Record_roundtrip_of .chacha20Poly1305Sha256 tls13RecordChaChaX64Real rfl

private theorem tls13RecordChaCha20_x64_tamper_reject :
    Tls13RecordTamperRejectProp .chacha20Poly1305Sha256 tls13RecordChaChaX64Real :=
  tls13Record_tamper_reject_of .chacha20Poly1305Sha256 tls13RecordChaChaX64Real rfl

/-! ## 2. Live Native SysV x86-64 ELF64 `.o` Emission, `cc` Link, & All-8-Unit Execution -/

meta section

private def emitUnitElf64 (label : String) (mod : Module) (expSyms : List Sym) :
    Lean.MetaM ByteArray := do
  let (_, code) ← match compileClosedMod x64Isa x64LegalTarget x64Frame.raBytes mod with
    | .ok p => pure p
    | .error e => throwError "{label}: compileModule failed: {e}"
  let lm ← match lowerDirectives expSyms code true true with
    | .ok m => pure m
    | .error e => throwError "{label}: ElfLower failed: {e}"
  if !lm.relocs.isEmpty then
    throwError "{label}: expected 0 ELF relocs, got {lm.relocs.length}"
  match emitElf64 lm (some expSyms) with
  | .ok bs => pure bs
  | .error e => throwError "{label}: emitElf64 failed: {e}"

private def fmtCBytes (name : String) (bs : List UInt8) : String :=
  let hexBytes := bs.map fun b =>
    s!"0x{Nat.digitChar (b.toNat / 16)}{Nat.digitChar (b.toNat % 16)}"
  s!"static const uint8_t {name}[{bs.length}] = \{" ++ String.intercalate "," hexBytes ++ "};\n"

open LeanQbe.T.Examples.Crypto in
private def mkNativeDriverC : String :=
  let cbsLbl := CbsCbb.asciiBytes "key"
  let cbsCtx : List UInt8 := [0xaa, 0xbb]
  let cbsHkdf := CbsCbb.encodeHkdfLabel 32 cbsLbl cbsCtx
  let cbsExp := CbsCbb.encodeU16BE (cbsHkdf.length + 4) ++ cbsHkdf ++ [0x01, 0x02, 0x03, 0x04]
  let gcm128Kiv := AesGcm.nistGcmTc3Key128 ++ AesGcm.nistGcmTc3Iv
  let gcm128Exp := AesGcm.nistGcmTc4Ct128 ++ AesGcm.nistGcmTc4Tag128
  let gcm256Kiv := AesGcm.nistGcmTc15Key ++ AesGcm.nistGcmTc3Iv
  let gcm256Exp := AesGcm.nistGcmTc16Ct ++ AesGcm.nistGcmTc16Tag
  let ks256Exp := tls13KeySched256Out rfc8448EcdheShared rfc8448ChShHash rfc8448ChSfHash
  let ks384Exp := tls13KeySched384Out rfc8448EcdheShared tls13Sha384ChShHash tls13Sha384ChSfHash
  let recA128Kiv := rfc8448ExpectedKeySchedule.clientAppKeys.key ++
    rfc8448ExpectedKeySchedule.clientAppKeys.iv
  let recA128Open := tls13UnpadMetaBytes rfc8448ClientAppPt.length 0x17 ++
    tls13PackInnerPlaintext rfc8448ClientAppPt 0x17 0
  let recA256Kiv := tls13Sha384ExpectedClientAppKeys.key ++ tls13Sha384ExpectedClientAppKeys.iv
  let recA256Pt := CbsCbb.asciiBytes "TLS 1.3 AES-256-GCM-SHA384"
  let recA256Open := tls13UnpadMetaBytes recA256Pt.length 0x17 ++
    tls13PackInnerPlaintext recA256Pt 0x17 2
  let recCcKiv := tls13ChaChaRec7Keys.key ++ tls13ChaChaRec7Keys.iv
  let recCcPt := CbsCbb.asciiBytes "TLS 1.3 ChaCha20-Poly1305"
  let recCcOpen := tls13UnpadMetaBytes recCcPt.length 0x17 ++
    tls13PackInnerPlaintext recCcPt 0x17 2
  "#include <stdint.h>\n#include <string.h>\n" ++
  "extern uint64_t cbs_cbb_roundtrip_entry(" ++
  "uint8_t*,const uint8_t*,size_t,const uint8_t*,size_t);\n" ++
  "extern uint64_t sha384_hash(uint8_t*,const uint8_t*,size_t,uint8_t*);\n" ++
  "extern uint64_t hmac_sha384(uint8_t*,const uint8_t*,size_t,const uint8_t*,size_t,uint8_t*);\n" ++
  "extern uint64_t hkdf_extract_sha384(uint8_t*,const uint8_t*,size_t,const uint8_t*,size_t," ++
  "uint8_t*);\n" ++
  "extern uint64_t hkdf_expand_sha384(uint8_t*,size_t,const uint8_t*,size_t,const uint8_t*," ++
  "size_t);\n" ++
  "extern uint64_t aes128_gcm_seal(uint8_t*,const uint8_t*,const uint8_t*,size_t,const uint8_t*," ++
  "size_t);\n" ++
  "extern uint64_t aes128_gcm_open(uint8_t*,const uint8_t*,const uint8_t*,size_t,const uint8_t*," ++
  "size_t);\n" ++
  "extern uint64_t aes256_gcm_seal(uint8_t*,const uint8_t*,const uint8_t*,size_t,const uint8_t*," ++
  "size_t);\n" ++
  "extern uint64_t aes256_gcm_open(uint8_t*,const uint8_t*,const uint8_t*,size_t,const uint8_t*," ++
  "size_t);\n" ++
  "extern uint64_t tls13_key_schedule_sha256(uint8_t*,const uint8_t*,const uint8_t*," ++
  "const uint8_t*);\n" ++
  "extern uint64_t tls13_key_schedule_sha384(uint8_t*,const uint8_t*,const uint8_t*," ++
  "const uint8_t*);\n" ++
  "extern uint64_t tls13_record_seal_aes128(uint8_t*,const uint8_t*,uint64_t,const uint8_t*," ++
  "size_t,uint64_t);\n" ++
  "extern uint64_t tls13_record_open_aes128(uint8_t*,const uint8_t*,uint64_t,const uint8_t*," ++
  "size_t);\n" ++
  "extern uint64_t tls13_record_seal_aes256(uint8_t*,const uint8_t*,uint64_t,const uint8_t*," ++
  "size_t,uint64_t);\n" ++
  "extern uint64_t tls13_record_open_aes256(uint8_t*,const uint8_t*,uint64_t,const uint8_t*," ++
  "size_t);\n" ++
  "extern uint64_t tls13_record_seal_chacha20(uint8_t*,const uint8_t*,uint64_t,const uint8_t*," ++
  "size_t,uint64_t);\n" ++
  "extern uint64_t tls13_record_open_chacha20(uint8_t*,const uint8_t*,uint64_t,const uint8_t*," ++
  "size_t);\n" ++
  fmtCBytes "v_cbs_lbl" cbsLbl ++ fmtCBytes "v_cbs_ctx" cbsCtx ++ fmtCBytes "v_cbs_exp" cbsExp ++
  fmtCBytes "v_sha_msg" Sha384.Spec.nistSha384AbcMsg ++
  fmtCBytes "v_sha_exp" Sha384.Spec.nistSha384AbcExpected ++
  fmtCBytes "v_hmac_k" Sha384.Spec.rfc4231Tc1Key ++
  fmtCBytes "v_hmac_m" Sha384.Spec.rfc4231Tc1Msg ++
  fmtCBytes "v_hmac_exp" Sha384.Spec.rfc4231Tc1Expected ++
  fmtCBytes "v_hkdf_s" Sha384.Spec.rfc5869Tc1Salt ++
  fmtCBytes "v_hkdf_ikm" Sha384.Spec.rfc5869Tc1Ikm ++
  fmtCBytes "v_hkdf_info" Sha384.Spec.rfc5869Tc1Info ++
  fmtCBytes "v_hkdf_prk" Sha384.Spec.rfc5869Tc1PrkExpected ++
  fmtCBytes "v_hkdf_okm" Sha384.Spec.rfc5869Tc1Okm42Expected ++
  fmtCBytes "v_g128_kiv" gcm128Kiv ++ fmtCBytes "v_g_aad" AesGcm.nistGcmTc4Aad ++
  fmtCBytes "v_g_pt" AesGcm.nistGcmTc4Pt ++ fmtCBytes "v_g128_exp" gcm128Exp ++
  fmtCBytes "v_g256_kiv" gcm256Kiv ++ fmtCBytes "v_g256_exp" gcm256Exp ++
  fmtCBytes "v_ks_ec" rfc8448EcdheShared ++
  fmtCBytes "v_ks256_sh" rfc8448ChShHash ++ fmtCBytes "v_ks256_sf" rfc8448ChSfHash ++
  fmtCBytes "v_ks256_exp" ks256Exp ++
  fmtCBytes "v_ks384_sh" tls13Sha384ChShHash ++ fmtCBytes "v_ks384_sf" tls13Sha384ChSfHash ++
  fmtCBytes "v_ks384_exp" ks384Exp ++
  fmtCBytes "v_ra128_kiv" recA128Kiv ++ fmtCBytes "v_ra128_pt" rfc8448ClientAppPt ++
  fmtCBytes "v_ra128_rec" rfc8448ClientAppRec0Expected ++ fmtCBytes "v_ra128_open" recA128Open ++
  fmtCBytes "v_ra256_kiv" recA256Kiv ++ fmtCBytes "v_ra256_pt" recA256Pt ++
  fmtCBytes "v_ra256_rec" tls13Aes256Rec2Expected ++ fmtCBytes "v_ra256_open" recA256Open ++
  fmtCBytes "v_rcc_kiv" recCcKiv ++ fmtCBytes "v_rcc_pt" recCcPt ++
  fmtCBytes "v_rcc_rec" tls13ChaChaRec7Expected ++ fmtCBytes "v_rcc_open" recCcOpen ++
  "static int is_zero(const uint8_t *p, size_t n) {\n" ++
  "  for (size_t i = 0; i < n; ++i) if (p[i] != 0) return 0;\n  return 1;\n}\n" ++
  "int main(void) {\n" ++
  "  uint8_t ws[4096], out48[48], wk[1400], bad[256], big[250];\n" ++
  "  memset(ws, 0, sizeof(ws)); memset(wk, 0, sizeof(wk)); memset(big, 0x41, sizeof(big));\n" ++
  "  if (cbs_cbb_roundtrip_entry(ws,v_cbs_lbl,sizeof(v_cbs_lbl),v_cbs_ctx,sizeof(v_cbs_ctx))!=1" ++
  "||memcmp(ws,v_cbs_exp,sizeof(v_cbs_exp))!=0) return 1;\n" ++
  "  if (cbs_cbb_roundtrip_entry(ws,big,sizeof(big),v_cbs_ctx,sizeof(v_cbs_ctx))!=0) return 2;\n" ++
  "  if (sha384_hash(out48,v_sha_msg,sizeof(v_sha_msg),wk)!=1||memcmp(out48,v_sha_exp,48)!=0)" ++
  " return 3;\n" ++
  "  if (hmac_sha384(out48,v_hmac_k,sizeof(v_hmac_k),v_hmac_m,sizeof(v_hmac_m),wk)!=1||" ++
  "memcmp(out48,v_hmac_exp,48)!=0) return 4;\n" ++
  "  if (hkdf_extract_sha384(out48,v_hkdf_s,sizeof(v_hkdf_s),v_hkdf_ikm,sizeof(v_hkdf_ikm),wk)" ++
  "!=1||memcmp(out48,v_hkdf_prk,48)!=0) return 5;\n" ++
  "  memset(ws,0,sizeof(ws)); if (hkdf_expand_sha384(ws,42,out48,48,v_hkdf_info," ++
  "sizeof(v_hkdf_info))!=1||memcmp(ws,v_hkdf_okm,42)!=0) return 6;\n" ++
  "  memset(ws,0,sizeof(ws)); if (aes128_gcm_seal(ws,v_g128_kiv,v_g_aad,sizeof(v_g_aad),v_g_pt," ++
  "sizeof(v_g_pt))!=1||memcmp(ws,v_g128_exp,sizeof(v_g128_exp))!=0) return 7;\n" ++
  "  memset(ws,0,sizeof(ws)); if (aes128_gcm_open(ws,v_g128_kiv,v_g_aad,sizeof(v_g_aad)," ++
  "v_g128_exp,sizeof(v_g128_exp))!=1||memcmp(ws,v_g_pt,sizeof(v_g_pt))!=0) return 8;\n" ++
  "  memcpy(bad,v_g128_exp,sizeof(v_g128_exp)); bad[sizeof(v_g128_exp)-1]^=1; memset(ws,0," ++
  "sizeof(ws)); if (aes128_gcm_open(ws,v_g128_kiv,v_g_aad,sizeof(v_g_aad),bad," ++
  "sizeof(v_g128_exp))!=0||!is_zero(ws,sizeof(v_g_pt))) return 9;\n" ++
  "  memset(ws,0,sizeof(ws)); if (aes256_gcm_seal(ws,v_g256_kiv,v_g_aad,sizeof(v_g_aad),v_g_pt," ++
  "sizeof(v_g_pt))!=1||memcmp(ws,v_g256_exp,sizeof(v_g256_exp))!=0) return 10;\n" ++
  "  memset(ws,0,sizeof(ws)); if (aes256_gcm_open(ws,v_g256_kiv,v_g_aad,sizeof(v_g_aad)," ++
  "v_g256_exp,sizeof(v_g256_exp))!=1||memcmp(ws,v_g_pt,sizeof(v_g_pt))!=0) return 11;\n" ++
  "  memcpy(bad,v_g256_exp,sizeof(v_g256_exp)); bad[sizeof(v_g256_exp)-1]^=1; memset(ws,0," ++
  "sizeof(ws)); if (aes256_gcm_open(ws,v_g256_kiv,v_g_aad,sizeof(v_g_aad),bad," ++
  "sizeof(v_g256_exp))!=0||!is_zero(ws,sizeof(v_g_pt))) return 12;\n" ++
  "  memset(ws,0,sizeof(ws)); if (tls13_key_schedule_sha256(ws,v_ks_ec,v_ks256_sh,v_ks256_sf)" ++
  "!=1||memcmp(ws,v_ks256_exp,sizeof(v_ks256_exp))!=0) return 13;\n" ++
  "  memset(ws,0,sizeof(ws)); if (tls13_key_schedule_sha384(ws,v_ks_ec,v_ks384_sh,v_ks384_sf)" ++
  "!=1||memcmp(ws,v_ks384_exp,sizeof(v_ks384_exp))!=0) return 14;\n" ++
  "  memset(ws,0,sizeof(ws)); if (tls13_record_seal_aes128(ws,v_ra128_kiv,0,v_ra128_pt," ++
  "sizeof(v_ra128_pt),0x17)!=1||memcmp(ws,v_ra128_rec,sizeof(v_ra128_rec))!=0) return 15;\n" ++
  "  memset(ws,0,sizeof(ws)); if (tls13_record_open_aes128(ws,v_ra128_kiv,0,v_ra128_rec," ++
  "sizeof(v_ra128_rec))!=1||memcmp(ws,v_ra128_open,sizeof(v_ra128_open))!=0) return 16;\n" ++
  "  memcpy(bad,v_ra128_rec,sizeof(v_ra128_rec)); bad[sizeof(v_ra128_rec)-1]^=1; memset(ws,0," ++
  "sizeof(ws)); if (tls13_record_open_aes128(ws,v_ra128_kiv,0,bad,sizeof(v_ra128_rec))!=0||" ++
  "!is_zero(ws,sizeof(v_ra128_open))) return 17;\n" ++
  "  memset(ws,0,sizeof(ws)); if (tls13_record_seal_aes256(ws,v_ra256_kiv,2,v_ra256_pt," ++
  "sizeof(v_ra256_pt),0x17+256*2)!=1||" ++
  "memcmp(ws,v_ra256_rec,sizeof(v_ra256_rec))!=0) return 18;\n" ++
  "  memset(ws,0,sizeof(ws)); if (tls13_record_open_aes256(ws,v_ra256_kiv,2,v_ra256_rec," ++
  "sizeof(v_ra256_rec))!=1||memcmp(ws,v_ra256_open,sizeof(v_ra256_open))!=0) return 19;\n" ++
  "  memcpy(bad,v_ra256_rec,sizeof(v_ra256_rec)); bad[sizeof(v_ra256_rec)-1]^=1; memset(ws,0," ++
  "sizeof(ws)); if (tls13_record_open_aes256(ws,v_ra256_kiv,2,bad,sizeof(v_ra256_rec))!=0||" ++
  "!is_zero(ws,sizeof(v_ra256_open))) return 20;\n" ++
  "  memset(ws,0,sizeof(ws)); if (tls13_record_seal_chacha20(ws,v_rcc_kiv,7,v_rcc_pt," ++
  "sizeof(v_rcc_pt),0x17+256*2)!=1||memcmp(ws,v_rcc_rec,sizeof(v_rcc_rec))!=0) return 21;\n" ++
  "  memset(ws,0,sizeof(ws)); if (tls13_record_open_chacha20(ws,v_rcc_kiv,7,v_rcc_rec," ++
  "sizeof(v_rcc_rec))!=1||memcmp(ws,v_rcc_open,sizeof(v_rcc_open))!=0) return 22;\n" ++
  "  memcpy(bad,v_rcc_rec,sizeof(v_rcc_rec)); bad[sizeof(v_rcc_rec)-1]^=0x80; memset(ws,0," ++
  "sizeof(ws)); if (tls13_record_open_chacha20(ws,v_rcc_kiv,7,bad,sizeof(v_rcc_rec))!=0||" ++
  "!is_zero(ws,sizeof(v_rcc_open))) return 23;\n" ++
  "  return 0;\n}\n"

open LeanQbe.T.Examples.Crypto in
#eval show Lean.MetaM Unit from do
  let specs : List (String × Module × List Sym) :=
    [ ("cbs_cbb", CbsCbb.cbsCbbUnit.mod, CbsCbb.cbsCbbExports)
    , ("sha384", Sha384.sha384Unit.mod, Sha384.sha384Exports)
    , ("aes_gcm", AesGcm.aesGcmUnit.mod, AesGcm.aesGcmExports)
    , ("tls13_ks256", tls13KeySched256Unit.mod, tls13KeySched256Exports)
    , ("tls13_ks384", tls13KeySched384Unit.mod, tls13KeySched384Exports)
    , ("tls13_rec_aes128", tls13RecordAesUnit.mod, tls13RecordAesExports)
    , ("tls13_rec_aes256", tls13RecordAes256Unit.mod, tls13RecordAes256Exports)
    , ("tls13_rec_chacha", tls13RecordChaChaUnit.mod, tls13RecordChaChaExports) ]
  let objs ← specs.mapM fun (nm, mod, exps) => do
    pure (nm, ← emitUnitElf64 nm mod exps)
  IO.FS.withTempDir fun dir => do
    let cPath := dir / "bssl_m2_x64_main.c"
    IO.FS.writeFile cPath mkNativeDriverC
    let mut linkArgs : Array String := #["-std=c99", "-O2", "-Wall", "-Werror", cPath.toString]
    for (nm, bytes) in objs do
      let objPath := dir / s!"{nm}.o"
      IO.FS.writeBinFile objPath bytes
      linkArgs := linkArgs.push objPath.toString
    let binPath := dir / "bssl_m2_x64.bin"
    linkArgs := linkArgs ++ #["-o", binPath.toString]
    let mut linked := false
    for cc in ["cc", "gcc", "clang"] do
      if !linked then
        if (← IO.Process.output { cmd := cc, args := linkArgs }).exitCode == 0 then linked := true
    if !linked then
      throwError "native x64 cc link failed"
    let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
    if runOut.exitCode != 0 then
      throwError "native x64 binary execution failed (rc={runOut.exitCode}):\n{runOut.stderr}"

end

private theorem recChaCha_x64_suite_std3 : True :=
  let _ := @tls13RecordChaChaX64Cert
  let _ := @tls13RecordChaChaX64_abiClean
  let _ := @tls13RecordChaChaX64_noBareRelLabel
  let _ := @tls13RecordChaChaX64Real
  let _ := @tls13RecordSealChaCha20_x64_sound
  let _ := @tls13RecordOpenChaCha20_x64_sound
  let _ := @tls13RecordChaCha20_x64_roundtrip
  let _ := @tls13RecordChaCha20_x64_tamper_reject
  trivial

#assert_std3 realizeLinked
#assert_std3 tls13RecordChaChaUnit
#assert_std3 realizeLinked
#assert_std3 tls13RecordChaChaUnit
#assert_std3 recChaCha_x64_suite_std3

end LeanQbeTest.T.BoringSslTls13X64Test
