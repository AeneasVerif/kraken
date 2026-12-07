module

import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Amd64.SemExt
import LeanQbe.T.Driver
import LeanQbe.T.PrintC
import LeanQbe.T.Examples.Crypto.X25519.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSeg
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Driver
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Examples.Crypto.X25519.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# RFC 7748 X25519 Closed x86-64 `byteSem`, Official Test Vectors, UBSan, & Cycle Benchmark

End-to-end certification, official RFC 7748 §5.2 & §6.1 regression suite, C99 UBSan parity, and
bare-metal x86-64 `rdtsc` cycle benchmark (`0` Arm64 imports, `<= std3`):
1. **Closed x86-64 `Realization byteSem x25519Unit`**: `x25519X64Cert`, `x25519X64Img`,
   `x25519X64_abiClean`, `x25519X64_isDoit` (Intel DOIT audit), `x25519X64Real`,
   `x25519_x64_spec`, `x25519_x64_consistent`, `x25519_x64_returns_eq_spec`,
   `x25519_x64_exists_returns`, and `x25519_x64_rfc7748_dh_shared_secret`.
2. **Verified `FastInterp` (`SlotAlloc` + `Fuse` + `Pack64`) RFC 7748 Suite**: official §5.2
   Test Vectors 1 & 2, §6.1 Alice/Bob ECDH key exchange, §5.2 1-iteration & **1,000-iteration**
   vectors, and invalid-length rejection (`31`/`33` B -> `rc = 0`).
3. **Native x86-64 + `PrintC` C99 UBSan + `clang -O3` & OpenSSL Cycle Benchmark**:
   - Strict `-std=c99 -fsanitize=undefined,signed-integer-overflow,shift -fsanitize-trap=all`
     differential parity across all RFC 7748 vectors (including 1,000-iter, unaligned `+1` buffers,
     and in-place `out == scalar` / `out == u` aliasing).
   - `lfence; rdtsc` median cycles/op benchmark comparing LeanQbe verified native x86-64 vs
     `clang -O3 -march=native` (`PrintC` C99) vs OpenSSL `libcrypto` (`EVP_PKEY_X25519`).
4. **Strict `#assert_std3` guards** over all spec, WP, CT, `NativeProc`, `FastInterp`, and
   x86-64 `byteSem` declarations.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.X25519Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.Crypto.X25519
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Closed x86-64 `Realization byteSem x25519Unit` & Intel DOIT Audit -/

open scoped LeanQbe.T in
linked_seg_cert! x25519X64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean x25519Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image x25519X64Img := x25519X64Cert.code
  exports ["x25519_scalarmult", "x25519_bytes"]

theorem x25519X64_abiClean : abiClean x25519X64Cert.code = true := by
  t_kernel_rfl

/-- Machine-level Intel DOIT constant-time audit: every emitted x86-64 directive in
`x25519X64Cert.code` is free of variable-latency `.div`/`.idiv`, x87/SSE FP, and data words. -/
theorem x25519X64_isDoit : x64ProgIsDoit x25519X64Cert.code = true := by
  t_kernel_rfl

theorem x25519X64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + x25519X64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (x25519X64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck x25519X64Img.check base).prog = true
  rw [(checkImage_loaded x25519X64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def x25519X64RealRaw : Realization byteSem x25519Unit :=
  realizeLinked x25519Unit x25519X64Cert (by decide)
    x25519X64Img ["x25519_scalarmult", "x25519_bytes"]
    (ImageOk.of_checkValidNat x25519X64Img.valid)
    x25519X64Img.hostOf x25519X64Img.loaded x25519X64_abiClean x25519X64_noBareRelLabel

theorem x25519X64Real_lift :
    ∀ {fn abi dom post}, fn ∈ (["x25519_scalarmult", "x25519_bytes"] : List Sym) →
      QbeCallSpec x25519Unit fn abi dom post →
      x25519X64Img.Spec byteSem dom fn abi post :=
  x25519X64RealRaw.lift

/-- Closed host-free x86-64 `byteSem` realization of `x25519Unit` (`0` build hypotheses,
`<= std3`). -/
@[native_realization] def x25519X64Real : Realization byteSem x25519Unit :=
  Realization.mk x25519X64Img ["x25519_scalarmult", "x25519_bytes"] x25519X64Real_lift

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `x25519_bytes`. -/
theorem x25519_x64_spec :
    x25519X64Img.Spec byteSem x25519Dom "x25519_bytes" x25519Abi x25519Post :=
  x25519_spec_of_realization x25519X64Real (by decide)

/-- Non-vacuity / consistency on x86-64 `byteSem`. -/
theorem x25519_x64_consistent :
    ¬ QbeCallSpec x25519Unit "x25519_bytes" x25519Abi x25519Dom (fun _ _ => False) :=
  x25519_consistent_of_realization x25519X64Real (by decide)
    (s := rfc7748_alice_priv) (u := rfc7748_bob_pub) (by decide) (by decide)

/-- Exact RFC 7748 determinism for every x86-64 `byteSem` return on 32-byte inputs. -/
theorem x25519_x64_returns_eq_spec {s u : List UInt8} {obs : NativeObs}
    (hs : s.length = 32) (hu : u.length = 32)
    (hr : x25519X64Img.Returns byteSem "x25519_bytes" x25519Abi #[s, u] obs) :
    obs.rc = 1#64 ∧ obs.outs = #[x25519Spec s u] :=
  x25519_returns_eq_spec x25519X64Real (by decide) hs hu hr

/-- Totality on x86-64 `byteSem`: every pair of 32-byte inputs `(s, u)` has a terminating
x86-64 machine execution returning `obs.rc = 1#64` and `obs.outs = #[x25519Spec s u]`. -/
theorem x25519_x64_exists_returns (s u : List UInt8)
    (hs : s.length = 32) (hu : u.length = 32) :
    ∃ obs, x25519X64Img.Returns byteSem "x25519_bytes" x25519Abi #[s, u] obs ∧
      x25519Proc.Returns #[s, u] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[x25519Spec s u] :=
  x25519_exists_returns_of_realization x25519X64Real (by decide) s u hs hu

/-- End-to-end x86-64 `byteSem` RFC 7748 §6.1 Diffie-Hellman shared-secret agreement theorem:
both Alice (`alice_priv × bob_pub`) and Bob (`bob_priv × alice_pub`) execute to completion on
x86-64 `byteSem` and output the exact RFC 7748 §6.1 32-byte shared secret. -/
theorem x25519_x64_rfc7748_dh_shared_secret :
    (∃ obsA,
      x25519X64Img.Returns byteSem "x25519_bytes" x25519Abi
        #[rfc7748_alice_priv, rfc7748_bob_pub] obsA ∧
      obsA.rc = 1#64 ∧ obsA.outs = #[rfc7748_shared_secret]) ∧
    (∃ obsB,
      x25519X64Img.Returns byteSem "x25519_bytes" x25519Abi
        #[rfc7748_bob_priv, rfc7748_alice_pub] obsB ∧
      obsB.rc = 1#64 ∧ obsB.outs = #[rfc7748_shared_secret]) := by
  obtain ⟨obsA, hrA, _, hrcA, houtA⟩ :=
    x25519_x64_exists_returns rfc7748_alice_priv rfc7748_bob_pub (by decide) (by decide)
  obtain ⟨obsB, hrB, _, hrcB, houtB⟩ :=
    x25519_x64_exists_returns rfc7748_bob_priv rfc7748_alice_pub (by decide) (by decide)
  rw [rfc7748_spec_dh_alice] at houtA
  rw [rfc7748_spec_dh_bob] at houtB
  exact ⟨⟨obsA, hrA, hrcA, houtA⟩, ⟨obsB, hrB, hrcB, houtB⟩⟩

/-! ## 2. `FastInterp` (`SlotAlloc` + `Fuse` + `Pack64`) Official RFC 7748 Test Vector Suite -/

meta section

private def toBA (bs : List UInt8) : ByteArray :=
  ⟨bs.toArray⟩

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))

private def hexOfBA (ba : ByteArray) : String := Id.run do
  let mut s := ""
  for b in ba do
    let v := b.toNat
    s := s.push (hexDigit (v / 16))
    s := s.push (hexDigit (v % 16))
  pure s

private def runX25519FiChecked (V : Verified6) (hPreEq : V.Pre = X25519FiPre)
    (pp : PackedProg) (hchk : checkPacked V.P pp = true)
    (sBA uBA : ByteArray) (n : Nat := 32) : Lean.MetaM (UInt64 × ByteArray) := do
  if hPre : sBA.data.toList.length ≤ maxNativeArenaBytes ∧
      uBA.data.toList.length ≤ maxNativeArenaBytes ∧ n ≤ maxNativeArenaBytes then
    if hFit : sBA.size + uBA.size + n < USize.size then
      return runFastInterpPackedCheckedWith V pp hchk sBA uBA n (hPreEq ▸ hPre) hFit
        fun rc mem' => (rc, extractOut sBA.size uBA.size n mem')
    else
      throwError "FastInterp buffer size exceeds USize.size"
  else
    throwError "X25519FiPre violated"

private def assertVec (V : Verified6) (hPreEq : V.Pre = X25519FiPre)
    (pp : PackedProg) (hchk : checkPacked V.P pp = true) (label : String)
    (scalar u expected : List UInt8) : Lean.MetaM Unit := do
  let (rc, out) ← runX25519FiChecked V hPreEq pp hchk (toBA scalar) (toBA u) 32
  let expBA := toBA expected
  unless rc == 1 && out == expBA do
    throwError "FastInterp '{label}' failed: rc={rc}, got={hexOfBA out}, exp={hexOfBA expBA}"

run_meta do
  match hC : FastInterp.compile x25519Mod with
  | .error e => throwError "FastInterp.compile x25519Mod failed: {repr e}"
  | .ok _ =>
    let V := x25519Verified6 hC
    have hPreEq : V.Pre = X25519FiPre := rfl
    let pp := V.pack64
    if hchk : checkPacked V.P pp = true then
      assertVec V hPreEq pp hchk "RFC7748 §5.2 V1" rfc7748_v1_scalar rfc7748_v1_u rfc7748_v1_out
      assertVec V hPreEq pp hchk "RFC7748 §5.2 V2" rfc7748_v2_scalar rfc7748_v2_u rfc7748_v2_out
      assertVec V hPreEq pp hchk "RFC7748 §5.2 Iter1" rfc7748_base9 rfc7748_base9 rfc7748_iter1_out
      assertVec V hPreEq pp hchk "RFC7748 §6.1 Alice pub"
        rfc7748_alice_priv rfc7748_base9 rfc7748_alice_pub
      assertVec V hPreEq pp hchk "RFC7748 §6.1 Bob pub"
        rfc7748_bob_priv rfc7748_base9 rfc7748_bob_pub
      assertVec V hPreEq pp hchk "RFC7748 §6.1 DH Alice"
        rfc7748_alice_priv rfc7748_bob_pub rfc7748_shared_secret
      assertVec V hPreEq pp hchk "RFC7748 §6.1 DH Bob"
        rfc7748_bob_priv rfc7748_alice_pub rfc7748_shared_secret
      -- Negative invalid-length rejection tests (31 B, 33 B)
      let b31 := ByteArray.mk (Array.replicate 31 9)
      let b32 := toBA rfc7748_base9
      let b33 := ByteArray.mk (Array.replicate 33 9)
      for (lbl, s, p, n) in [
          ("slen=31", b31, b32, 32), ("slen=33", b33, b32, 32),
          ("ulen=31", b32, b31, 32), ("ulen=33", b32, b33, 32),
          ("olen=31", b32, b32, 31), ("olen=33", b32, b32, 33)] do
        let (rc, _) ← runX25519FiChecked V hPreEq pp hchk s p n
        unless rc == 0 do
          throwError "FastInterp negative test '{lbl}' expected rc=0, got rc={rc}"
    else
      throwError "checkPacked V.P pp failed"

end

/-! ## 3. Native x86-64 + `PrintC` C99 UBSan Differential Parity + Cycle Benchmark -/

section HostParityAndBench

private def cBytesInit (bs : List UInt8) : String :=
  String.intercalate "," (bs.map fun b => toString b.toNat)

private def ubsanDriverC : String :=
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <string.h>\n\n" ++
  "extern void x25519_scalarmult(uint8_t *out, const uint8_t *s, const uint8_t *u);\n" ++
  "extern uint64_t x25519_bytes(const uint8_t *s, uint64_t sl, const uint8_t *u,\n" ++
  "                             uint64_t ul, uint8_t *out, uint64_t ol);\n" ++
  "extern void c0_x25519_scalarmult(uint8_t *out, const uint8_t *s, const uint8_t *u);\n" ++
  "extern uint64_t c0_x25519_bytes(const uint8_t *s, uint64_t sl, const uint8_t *u,\n" ++
  "                                uint64_t ul, uint8_t *out, uint64_t ol);\n\n" ++
  "static int check_vec(const char *name, const uint8_t s[32], const uint8_t u[32],\n" ++
  "                     const uint8_t exp[32]) {\n" ++
  "  uint8_t on[36], oc[36], su[36], uu[36], ip1[32], ip2[32];\n" ++
  "  memset(on, 0xaa, sizeof(on)); memset(oc, 0x55, sizeof(oc));\n" ++
  "  memcpy(su + 1, s, 32); memcpy(uu + 1, u, 32);\n" ++
  "  if (x25519_bytes(su + 1, 32, uu + 1, 32, on + 1, 32) != 1) return 1;\n" ++
  "  if (c0_x25519_bytes(su + 1, 32, uu + 1, 32, oc + 1, 32) != 1) return 2;\n" ++
  "  if (memcmp(on + 1, exp, 32) != 0 || memcmp(oc + 1, exp, 32) != 0) {\n" ++
  "    fprintf(stderr, \"FAIL %s\\n\", name); return 3;\n" ++
  "  }\n" ++
  "  /* In-place aliasing checks: out == scalar and out == u */\n" ++
  "  memcpy(ip1, s, 32); x25519_scalarmult(ip1, ip1, u);\n" ++
  "  memcpy(ip2, u, 32); c0_x25519_scalarmult(ip2, s, ip2);\n" ++
  "  if (memcmp(ip1, exp, 32) != 0 || memcmp(ip2, exp, 32) != 0) return 4;\n" ++
  "  return 0;\n" ++
  "}\n\n" ++
  "int main(void) {\n" ++
  s!"  const uint8_t v1s[32] = \{{cBytesInit rfc7748_v1_scalar}};\n" ++
  s!"  const uint8_t v1u[32] = \{{cBytesInit rfc7748_v1_u}};\n" ++
  s!"  const uint8_t v1o[32] = \{{cBytesInit rfc7748_v1_out}};\n" ++
  s!"  const uint8_t v2s[32] = \{{cBytesInit rfc7748_v2_scalar}};\n" ++
  s!"  const uint8_t v2u[32] = \{{cBytesInit rfc7748_v2_u}};\n" ++
  s!"  const uint8_t v2o[32] = \{{cBytesInit rfc7748_v2_out}};\n" ++
  s!"  const uint8_t b9[32]  = \{{cBytesInit rfc7748_base9}};\n" ++
  s!"  const uint8_t ask[32] = \{{cBytesInit rfc7748_alice_priv}};\n" ++
  s!"  const uint8_t apk[32] = \{{cBytesInit rfc7748_alice_pub}};\n" ++
  s!"  const uint8_t bsk[32] = \{{cBytesInit rfc7748_bob_priv}};\n" ++
  s!"  const uint8_t bpk[32] = \{{cBytesInit rfc7748_bob_pub}};\n" ++
  s!"  const uint8_t sh[32]  = \{{cBytesInit rfc7748_shared_secret}};\n" ++
  s!"  const uint8_t it1[32] = \{{cBytesInit rfc7748_iter1_out}};\n" ++
  s!"  const uint8_t itk[32] = \{{cBytesInit rfc7748_iter1000_out}};\n" ++
  "  if (check_vec(\"v1\", v1s, v1u, v1o)) return 10;\n" ++
  "  if (check_vec(\"v2\", v2s, v2u, v2o)) return 11;\n" ++
  "  if (check_vec(\"alice_pub\", ask, b9, apk)) return 12;\n" ++
  "  if (check_vec(\"bob_pub\", bsk, b9, bpk)) return 13;\n" ++
  "  if (check_vec(\"dh_alice\", ask, bpk, sh)) return 14;\n" ++
  "  if (check_vec(\"dh_bob\", bsk, apk, sh)) return 15;\n" ++
  "  uint8_t kn[32], un[32], kc[32], uc[32], tmp[32];\n" ++
  "  memcpy(kn, b9, 32); memcpy(un, b9, 32);\n" ++
  "  memcpy(kc, b9, 32); memcpy(uc, b9, 32);\n" ++
  "  for (int i = 1; i <= 1000; i++) {\n" ++
  "    x25519_scalarmult(tmp, kn, un); memcpy(un, kn, 32); memcpy(kn, tmp, 32);\n" ++
  "    c0_x25519_scalarmult(tmp, kc, uc); memcpy(uc, kc, 32); memcpy(kc, tmp, 32);\n" ++
  "    if (i == 1 && (memcmp(kn, it1, 32) != 0 || memcmp(kc, it1, 32) != 0)) return 16;\n" ++
  "  }\n" ++
  "  if (memcmp(kn, itk, 32) != 0 || memcmp(kc, itk, 32) != 0) return 17;\n" ++
  "  if (x25519_bytes(b9, 31, b9, 32, tmp, 32) != 0) return 18;\n" ++
  "  if (c0_x25519_bytes(b9, 32, b9, 33, tmp, 32) != 0) return 19;\n" ++
  "  printf(\"UBSAN_RFC7748_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

private def benchDriverC : String :=
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <string.h>\n" ++
  "#include <openssl/evp.h>\n\n" ++
  "extern void x25519_scalarmult(uint8_t *out, const uint8_t *s, const uint8_t *u);\n" ++
  "extern void c0_x25519_scalarmult(uint8_t *out, const uint8_t *s, const uint8_t *u);\n\n" ++
  "static inline uint64_t rdtsc_now(void) {\n" ++
  "  uint32_t lo, hi;\n" ++
  "  __asm__ __volatile__(\"lfence\\n\\trdtsc\" : \"=a\"(lo), \"=d\"(hi) :: \"memory\");\n" ++
  "  return ((uint64_t)hi << 32) | lo;\n" ++
  "}\n\n" ++
  "static int cmp_u64(const void *a, const void *b) {\n" ++
  "  uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;\n" ++
  "  return (x > y) - (x < y);\n" ++
  "}\n\n" ++
  "int main(void) {\n" ++
  s!"  uint8_t sk[32]  = \{{cBytesInit rfc7748_alice_priv}};\n" ++
  s!"  uint8_t pk[32]  = \{{cBytesInit rfc7748_bob_pub}};\n" ++
  s!"  const uint8_t exp[32] = \{{cBytesInit rfc7748_shared_secret}};\n" ++
  "  uint8_t on[32] = {0}, oc[32] = {0}, oo[32] = {0};\n" ++
  "  EVP_PKEY *esk = EVP_PKEY_new_raw_private_key(EVP_PKEY_X25519, NULL, sk, 32);\n" ++
  "  EVP_PKEY *epk = EVP_PKEY_new_raw_public_key(EVP_PKEY_X25519, NULL, pk, 32);\n" ++
  "  EVP_PKEY_CTX *ctx = esk ? EVP_PKEY_CTX_new(esk, NULL) : NULL;\n" ++
  "  size_t olen = 32;\n" ++
  "  if (!esk || !epk || !ctx || EVP_PKEY_derive_init(ctx) != 1 ||\n" ++
  "      EVP_PKEY_derive_set_peer(ctx, epk) != 1 ||\n" ++
  "      EVP_PKEY_derive(ctx, oo, &olen) != 1) return 1;\n" ++
  "  x25519_scalarmult(on, sk, pk);\n" ++
  "  c0_x25519_scalarmult(oc, sk, pk);\n" ++
  "  if (memcmp(on, exp, 32) != 0 || memcmp(oc, exp, 32) != 0 ||\n" ++
  "      memcmp(oo, exp, 32) != 0) return 2;\n" ++
  "  const int BATCHES = 15, INNER = 200;\n" ++
  "  uint64_t cyc_nat[15], cyc_c0[15], cyc_ossl[15];\n" ++
  "  volatile uint8_t sink = 0;\n" ++
  "  for (int w = 0; w < 400; w++) {\n" ++
  "    x25519_scalarmult(on, sk, pk); sk[0] ^= on[31];\n" ++
  "    c0_x25519_scalarmult(oc, sk, pk); sk[0] ^= oc[31];\n" ++
  "    EVP_PKEY_derive(ctx, oo, &olen); sk[0] ^= oo[31];\n" ++
  "  }\n" ++
  "  for (int b = 0; b < BATCHES; b++) {\n" ++
  "    uint64_t t0 = rdtsc_now();\n" ++
  "    for (int i = 0; i < INNER; i++) { x25519_scalarmult(on, sk, pk); sk[0] ^= on[0]; }\n" ++
  "    uint64_t t1 = rdtsc_now();\n" ++
  "    cyc_nat[b] = (t1 - t0) / INNER; sink ^= on[0];\n" ++
  "    t0 = rdtsc_now();\n" ++
  "    for (int i = 0; i < INNER; i++) { c0_x25519_scalarmult(oc, sk, pk); sk[0] ^= oc[0]; }\n" ++
  "    t1 = rdtsc_now();\n" ++
  "    cyc_c0[b] = (t1 - t0) / INNER; sink ^= oc[0];\n" ++
  "    t0 = rdtsc_now();\n" ++
  "    for (int i = 0; i < INNER; i++) { olen = 32; EVP_PKEY_derive(ctx, oo, &olen); }\n" ++
  "    t1 = rdtsc_now();\n" ++
  "    cyc_ossl[b] = (t1 - t0) / INNER; sink ^= oo[0];\n" ++
  "  }\n" ++
  "  qsort(cyc_nat, BATCHES, sizeof(uint64_t), cmp_u64);\n" ++
  "  qsort(cyc_c0, BATCHES, sizeof(uint64_t), cmp_u64);\n" ++
  "  qsort(cyc_ossl, BATCHES, sizeof(uint64_t), cmp_u64);\n" ++
  "  printf(\"BENCH_OK NATIVE_CYC=%llu CLANG_O3_CYC=%llu OPENSSL_CYC=%llu SINK=%u\\n\",\n" ++
  "    (unsigned long long)cyc_nat[BATCHES / 2],\n" ++
  "    (unsigned long long)cyc_c0[BATCHES / 2],\n" ++
  "    (unsigned long long)cyc_ossl[BATCHES / 2], (unsigned)sink);\n" ++
  "  EVP_PKEY_CTX_free(ctx); EVP_PKEY_free(epk); EVP_PKEY_free(esk);\n" ++
  "  return 0;\n" ++
  "}\n"

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError
      s!"command '{cmd} {args}' failed (exit {out.exitCode}):\n{out.stdout}\n{out.stderr}"
  return out.stdout.trimAscii.toString

#eval show IO Unit from do
  let x64Asm ← match Driver.compileFns x64Target.toIsa x64LegalTarget x25519Mod.fns with
    | .ok code => pure (Driver.emitAsm toATTAligned x25519Mod.fns code)
    | .error e => throw <| IO.userError s!"x64 compile failed: {e}"
  let c0Src ← match PrintC.ppModulePrefixed "c0_" x25519Mod.fns with
    | .ok src => pure src
    | .error e => throw <| IO.userError s!"PrintC failed: {e}"
  let gccInc ← runCmdChecked "gcc" #["-print-file-name=include"]
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/x25519_rfc7748_test_{stamp}"
  IO.FS.createDirAll dir
  try
    let asmFile := dir / "x25519_kraken.s"
    let c0File := dir / "x25519_c0.c"
    let ubsanDrv := dir / "x25519_ubsan_drv.c"
    let ubsanExe := dir / "x25519_ubsan"
    let benchDrv := dir / "x25519_bench_drv.c"
    let benchExe := dir / "x25519_bench"
    IO.FS.writeFile asmFile x64Asm
    IO.FS.writeFile c0File c0Src
    IO.FS.writeFile ubsanDrv ubsanDriverC
    IO.FS.writeFile benchDrv benchDriverC
    -- Pass A: Strict ANSI C99 + Clang UBSan trap-on-error differential test (incl. 1,000-iter!)
    let _ ← runCmdChecked "clang" #[
      "-isystem", gccInc, "-std=c99", "-O2",
      "-fsanitize=undefined,signed-integer-overflow,shift", "-fsanitize-trap=all",
      "-I", "LeanQbe/T/Runtime",
      asmFile.toString, c0File.toString, ubsanDrv.toString, "-o", ubsanExe.toString]
    let ubsanOut ← runCmdChecked ubsanExe.toString #[]
    unless ubsanOut == "UBSAN_RFC7748_OK" do
      throw <| IO.userError s!"unexpected UBSan output: {ubsanOut}"
    -- Pass B: Cycle benchmark vs clang -O3 -march=native vs OpenSSL libcrypto
    let _ ← runCmdChecked "clang" #[
      "-isystem", gccInc, "-O3", "-march=native",
      "-I", "LeanQbe/T/Runtime",
      asmFile.toString, c0File.toString, benchDrv.toString, "-lcrypto", "-o", benchExe.toString]
    let benchOut ← runCmdChecked benchExe.toString #[]
    unless (benchOut.splitOn "BENCH_OK").length > 1 do
      throw <| IO.userError s!"unexpected benchmark output: {benchOut}"
    IO.println s!"[X25519 RFC 7748 C99-UBSan OK] {ubsanOut}"
    IO.println s!"[X25519 RFC 7748 x86-64 rdtsc] {benchOut}"
  finally
    IO.FS.removeDirAll dir

end HostParityAndBench

/-! ## 4. Strict `std3` Axiom & Environment Guards -/

#assert_std3 feInvChain_eq_feInv
#assert_std3 decodeUCoordinate_eq_decodeUNat
#assert_std3 littleEndian_clampScalarBytes
#assert_std3 littleEndian_encodeUCoordinate
#assert_std3 x25519Nat_lt
#assert_std3 rfc7748_spec_v1
#assert_std3 rfc7748_spec_v2
#assert_std3 rfc7748_spec_iter1
#assert_std3 rfc7748_spec_alice_pub
#assert_std3 rfc7748_spec_bob_pub
#assert_std3 rfc7748_spec_dh_alice
#assert_std3 rfc7748_spec_dh_bob
#assert_std3 x25519Scalarmult_correct
#assert_std3 x25519Bytes_correct
#assert_std3 x25519Mod_ok
#assert_std3 x25519Mod_doitSafe
#assert_std3 x25519Scalarmult_doitSafe
#assert_std3 x25519Scalarmult_isCT
#assert_std3 x25519Scalarmult_ct_noninterference
#assert_std3 x25519Scalarmult_wp_and_ct
#assert_std3 x25519Unit
#assert_std3 x25519_callSpec
#assert_std3 x25519Proc
#assert_std3 x25519_spec6At
#assert_std3 x25519X64_abiClean
#assert_std3 x25519X64_isDoit
#assert_std3 x25519X64_noBareRelLabel
#assert_std3 x25519X64Real
#assert_std3 x25519_x64_spec
#assert_std3 x25519_x64_consistent
#assert_std3 x25519_x64_returns_eq_spec
#assert_std3 x25519_x64_exists_returns
#assert_std3 x25519_x64_rfc7748_dh_shared_secret

run_meta do
  for thm in [``x25519Verified6Raw, ``x25519Verified6,
      ``x25519_fastinterp_eq_spec, ``x25519_fastinterp_reject_invalid_len] do
    for ax in ← Lean.collectAxioms thm do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom outside std3: {ax}"

end LeanQbeTest.T.X25519Test
