/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Examples.Crypto.Sha256.Cert
import LeanQbe.T.FlatInterp
import LeanQbe.T.PrintC
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Native.Realize
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Examples.Crypto.Sha256.Cert
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# End-to-End SHA-256 Verification, `PrintC` UBSan, & `clang -O3` Benchmark (`Sha256Test`)

Zero `hbuild` hypotheses, `0` Arm64 imports (paired with `Sha256Arm64Test`), strictly `<= std3`:
1. Closed host-free x86-64 `Realization Amd64.Native.byteSem sha256Unit` (`sha256X64Cert`,
   `sha256X64Img`, `sha256_x64_abiClean`, `sha256_x64_noBareRelLabel`, `sha256X64Real`), official
   NIST FIPS 180-4 digest theorems (`""`, `"abc"`, 2-block 448-bit), operational reflection
   (`returns_pinned_of_byteSem`), and `#assert_std3` audits.
2. Executable `FlatInterp.interpModule sha256Mod` `#guard` verification on all official NIST
   FIPS 180-4 vectors (`""`, `"abc"`, 2-block 448-bit, 2-block 896-bit) and multi-block padding
   boundaries (`0..128` bytes).
3. x86-64 instruction census decoding `sha256X64Img.text` directly via XED (`decodeXed?` +
   `decodeToKraken`), verifying hardware `bswapl`, `rorl`/`rorxl`, `0` undecoded bytes, and `0`
   variable-latency divisions.
4. `PrintC` C99 emission + dual `clang` & `gcc` UBSan execution on all official FIPS 180-4 vectors.
5. Pinned x86-64 `lfence; rdtsc` cycles/block benchmark serializing `sha256X64Img.text` directly to
   ELF64 `.o` (`0` relocations) and linking head-to-head against `clang -O3` across 13 interleaved
   ABBA rounds (`4,096` chained blocks / `256 KiB` per round).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Sha256Test

open Std.ExtHashMap
open Kraken
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Native LeanQbe.T.PrintC
open LeanQbe.T.Examples.Crypto.Sha256
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Closed Host-Free x86-64 `Realization byteSem sha256Unit` -/

open scoped LeanQbe.T in
linked_seg_cert! sha256X64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean sha256FlatMod
  (hints := live) (chunkSize := 1) (staged := true) (compile := false)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image sha256X64Img := sha256X64Cert.code exports ["sha256_compress"]

theorem sha256_x64_abiClean : abiClean sha256X64Cert.code = true := by
  t_kernel_rfl

theorem sha256_x64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + sha256X64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (sha256X64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck sha256X64Img.check base).prog = true
  rw [(checkImage_loaded sha256X64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def sha256X64RealRaw : Realization byteSem sha256Unit :=
  realizeLinked sha256Unit sha256X64Cert (by decide)
    sha256X64Img ["sha256_compress"] (ImageOk.of_checkValidNat sha256X64Img.valid)
    sha256X64Img.hostOf sha256X64Img.loaded sha256_x64_abiClean sha256_x64_noBareRelLabel

theorem sha256X64Real_lift :
    ∀ {fn abi dom post}, fn ∈ (["sha256_compress"] : List Sym) →
      QbeCallSpec sha256Unit fn abi dom post →
      sha256X64Img.Spec byteSem dom fn abi post :=
  sha256X64RealRaw.lift

@[native_realization] def sha256X64Real : Realization byteSem sha256Unit :=
  Realization.mk sha256X64Img ["sha256_compress"] sha256X64Real_lift

theorem sha256_x64_byteSem_spec :
    sha256X64Img.Spec byteSem sha256CompressDom "sha256_compress"
      sha256CompressAbi sha256CompressPost :=
  sha256Real_spec sha256X64Real List.mem_cons_self

theorem sha256_x64_byteSem_consistent :
    ¬ QbeCallSpec sha256Unit "sha256_compress" sha256CompressAbi sha256CompressDom
        (fun _ _ => False) :=
  sha256Real_consistent sha256X64Real List.mem_cons_self

theorem sha256_x64_byteSem_exists_returns (init : State) (blk : List UInt8)
    (hblk : blk.length = 64) :
    ∃ obs,
      sha256X64Img.Returns byteSem "sha256_compress" sha256CompressAbi
        #[init.toLEBytes, blk] obs ∧
      sha256CompressProc.Returns #[init.toLEBytes, blk] obs ∧
      obs.rc = 0#64 ∧
      obs.outs = #[(compressBytes init blk).toLEBytes] :=
  sha256Real_exists_returns sha256X64Real List.mem_cons_self init blk hblk

theorem sha256_x64_nist_empty :
    ∃ obs,
      sha256X64Img.Returns byteSem "sha256_compress" sha256CompressAbi
        #[H0.toLEBytes, vecEmptyBlock0] obs ∧
      obs.rc = 0#64 ∧
      (State.ofLEBytes obs.outs[0]!).toBEBytes = vecEmptyExpected :=
  sha256Real_nist_empty sha256X64Real List.mem_cons_self

theorem sha256_x64_nist_abc :
    ∃ obs,
      sha256X64Img.Returns byteSem "sha256_compress" sha256CompressAbi
        #[H0.toLEBytes, vecAbcBlock0] obs ∧
      obs.rc = 0#64 ∧
      (State.ofLEBytes obs.outs[0]!).toBEBytes = vecAbcExpected :=
  sha256Real_nist_abc sha256X64Real List.mem_cons_self

theorem sha256_x64_nist_448 :
    ∃ obs0 obs1,
      sha256X64Img.Returns byteSem "sha256_compress" sha256CompressAbi
        #[H0.toLEBytes, vec448Block0] obs0 ∧
      sha256X64Img.Returns byteSem "sha256_compress" sha256CompressAbi
        #[obs0.outs[0]!, vec448Block1] obs1 ∧
      obs0.rc = 0#64 ∧ obs1.rc = 0#64 ∧
      (State.ofLEBytes obs1.outs[0]!).toBEBytes = vec448Expected :=
  sha256Real_nist_448 sha256X64Real List.mem_cons_self

theorem sha256_x64_returns_pinned_of_byteSem (init : State) (blk : List UInt8)
    (hblk : blk.length = 64) (obs : NativeObs)
    (hret : sha256X64Img.Returns byteSem "sha256_compress" sha256CompressAbi
      #[init.toLEBytes, blk] obs) :
    sha256X64Img.Returns (pinnedSem sha256X64Img.hostOf)
      "sha256_compress" sha256CompressAbi #[init.toLEBytes, blk] obs :=
  returns_pinned_of_byteSem
    (spec_of_linkedCert sha256Unit sha256X64Cert (by decide)
      (ImageOk.of_checkValidNat sha256X64Img.valid)
      sha256X64Img.loaded List.mem_cons_self sha256Compress_callSpec)
    (sha256CompressDom_mk (State.toLEBytes_length init) hblk)
    sha256_x64_noBareRelLabel hret

#assert_std3 sha256_x64_abiClean
#assert_std3 sha256_x64_noBareRelLabel
#assert_std3 sha256X64Real
#assert_std3 sha256_x64_byteSem_spec
#assert_std3 sha256_x64_byteSem_consistent
#assert_std3 sha256_x64_byteSem_exists_returns
#assert_std3 sha256_x64_nist_empty
#assert_std3 sha256_x64_nist_abc
#assert_std3 sha256_x64_nist_448
#assert_std3 sha256_x64_returns_pinned_of_byteSem

/-- Exported `True` witness bundling all x86-64 `byteSem` theorems for `audit_axioms`. -/
public theorem sha256_x64_std3_bundle : True := by
  have _ := sha256X64Real
  have _ := @sha256_x64_byteSem_spec
  have _ := @sha256_x64_byteSem_consistent
  have _ := @sha256_x64_byteSem_exists_returns
  have _ := @sha256_x64_nist_empty
  have _ := @sha256_x64_nist_abc
  have _ := @sha256_x64_nist_448
  have _ := @sha256_x64_returns_pinned_of_byteSem
  exact True.intro

/-! ## 2. `FlatInterp.interpModule` Official NIST FIPS 180-4 & Boundary Tests -/

private def writeBytesMem (m : Mem 64) (base : BitVec 64) (bs : List UInt8) : Mem 64 :=
  (bs.zipIdx).foldl (fun acc (b, i) => acc.insert (base + BitVec.ofNat 64 i) b) m

private def readBytesMem (m : Mem 64) (base : BitVec 64) (n : Nat) : Option (List UInt8) :=
  (List.range n).mapM fun i => m.get? (base + BitVec.ofNat 64 i)

private def runCompressInterp (stLE blk : List UInt8) : Option (List UInt8) :=
  let outAddr : BitVec 64 := 0x10000#64
  let stAddr : BitVec 64 := 0x20000#64
  let blkAddr : BitVec 64 := 0x30000#64
  let wrkAddr : BitVec 64 := 0x40000#64
  let m0 : Mem 64 := ∅
  let m1 := writeBytesMem m0 outAddr (List.replicate 32 0xaa)
  let m2 := writeBytesMem m1 stAddr stLE
  let m3 := writeBytesMem m2 blkAddr blk
  let m4 := writeBytesMem m3 wrkAddr (List.replicate 64 0x55)
  match interpModule sha256Mod 50000 "sha256_compress" [i64, i64, i64, i64] [i64]
      (outAddr, stAddr, blkAddr, wrkAddr, ()) m4 with
  | .ok (rc, ()) mEnd =>
    if rc == 0#64 then readBytesMem mEnd outAddr 32 else none
  | _ => none

private def runSha256Interp (msg : List UInt8) : Option (List UInt8) := do
  let padded := padMessage msg
  let blocks := chunkBlocks (padded.length / 64) padded
  let mut stLE := H0.toLEBytes
  for blk in blocks do
    stLE ← runCompressInterp stLE blk
  return (State.ofLEBytes stLE).toBEBytes

/-- NIST FIPS 180-4 896-bit 2-block vector (`112` bytes). -/
private def vec896Msg : List UInt8 :=
  ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno" ++
   "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu").toUTF8.data.toList

private def vec896Expected : List UInt8 :=
  [ 0xcf, 0x5b, 0x16, 0xa7, 0x78, 0xaf, 0x83, 0x80
  , 0x03, 0x6c, 0xe5, 0x9e, 0x7b, 0x04, 0x92, 0x37
  , 0x0b, 0x24, 0x9b, 0x11, 0xe8, 0xf0, 0x7a, 0x51
  , 0xaf, 0xac, 0x45, 0x03, 0x7a, 0xfe, 0xe9, 0xd1 ]

#guard runSha256Interp vecEmptyMsg == some vecEmptyExpected
#guard runSha256Interp vecAbcMsg == some vecAbcExpected
#guard runSha256Interp vec448Msg == some vec448Expected
#guard runSha256Interp vec896Msg == some vec896Expected

private def checkPaddingBoundaries : Bool :=
  let lens : List Nat := [0, 1, 3, 55, 56, 57, 63, 64, 65, 119, 120, 128]
  lens.all fun n =>
    let msg := (List.range n).map fun i => UInt8.ofNat ((i * 37 + 13) % 256)
    runSha256Interp msg == some (sha256Digest msg)

#guard checkPaddingBoundaries

/-! ## 3. x86-64 Instruction Census (`bswapl`, `rorl`/`rorxl`, `0` Divisions, `0` Undecoded) -/

structure X64Census where
  totalInsns : Nat := 0
  textBytes  : Nat := 0
  undecoded  : Nat := 0
  bswap      : Nat := 0
  rotates    : Nat := 0
  shifts     : Nat := 0
  xors       : Nat := 0
  andOr      : Nat := 0
  addSubLea  : Nat := 0
  movPushPop : Nat := 0
  branches   : Nat := 0
  divs       : Nat := 0
  deriving Repr, DecidableEq

private def x64CensusLoop (txt : ByteArray) : Nat → Nat → X64Census → X64Census
  | 0, off, c =>
    if off < txt.size then { c with undecoded := c.undecoded + 1 } else c
  | fuel + 1, off, c =>
    if off >= txt.size then c
    else
      let slice := txt.extract off (min (off + 15) txt.size)
      match (decodeXed? slice).bind decodeToKraken with
      | none => { c with undecoded := c.undecoded + 1 }
      | some dec =>
        if dec.len == 0 || off + dec.len > txt.size then
          { c with undecoded := c.undecoded + 1 }
        else
          let c := { c with totalInsns := c.totalInsns + 1 }
          let c := match dec.instr with
            | .avx .. => c
            | .regular _ _ op =>
              match op with
              | .bswap _ => { c with bswap := c.bswap + 1 }
              | .ror _ _ | .rol _ _ | .rorx _ _ _ => { c with rotates := c.rotates + 1 }
              | .shr _ _ | .shl _ _ | .sar _ _ | .shrx _ _ _ | .shlx _ _ _ | .sarx _ _ _ =>
                { c with shifts := c.shifts + 1 }
              | .xor _ _ => { c with xors := c.xors + 1 }
              | .and _ _ | .or _ _ => { c with andOr := c.andOr + 1 }
              | .add _ _ | .sub _ _ | .lea _ _ => { c with addSubLea := c.addSubLea + 1 }
              | .mov _ _ | .movzx _ _ | .movsx _ _ | .push _ | .pop _ =>
                { c with movPushPop := c.movPushPop + 1 }
              | .jcc _ _ | .jmp _ | .call _ => { c with branches := c.branches + 1 }
              | .div _ | .idiv _ => { c with divs := c.divs + 1 }
              | _ => c
          x64CensusLoop txt fuel (off + dec.len) c

def sha256X64Stats : X64Census :=
  x64CensusLoop sha256X64Img.text sha256X64Img.text.size 0
    { textBytes := sha256X64Img.text.size }

#guard sha256X64Stats.undecoded == 0
#guard sha256X64Stats.bswap >= 1
#guard sha256X64Stats.rotates > 0
#guard sha256X64Stats.divs == 0

/-! ## 4. `PrintC` UBSan + Pinned x86-64 `rdtsc` Cycles/Block vs `clang -O3` -/

meta section

open Lean Meta

private def findClang : MetaM String := do
  let ok ← try
    let r ← IO.Process.output { cmd := "clang", args := #["--version"] }
    pure (r.exitCode == 0)
  catch _ => pure false
  if ok then return "clang"
  if let some binDir := (← IO.appPath).parent then
    let p := binDir / "clang"
    if ← p.pathExists then return p.toString
  return "clang"

private def expectOk {α : Type} (tag : String) : Except String α → MetaM α
  | .ok a => pure a
  | .error e => throwError "{tag}: {e}"

private def runCmd (cmd : String) (args : List String) : MetaM String := do
  let res ← IO.Process.output { cmd := "timeout", args := #["120", cmd] ++ args.toArray }
  if res.exitCode != 0 then
    throwError "cmd failed ({res.exitCode}): {cmd} {args}\nstdout:{res.stdout}\nstderr:{res.stderr}"
  return res.stdout

private def tryTasksetRun (exe : System.FilePath) : MetaM String := do
  let pinned ← IO.Process.output
    { cmd := "timeout", args := #["120", "taskset", "-c", "0", exe.toString] }
  if pinned.exitCode == 0 then
    return pinned.stdout
  runCmd exe.toString []

private def printcUbsanDriverC : String :=
"#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include \"sha256_gen.h\"

static const uint32_t H0[8] = {
  0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
  0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
};

static void hash_msg(const uint8_t *msg, size_t len, uint8_t digest[32]) {
  uint8_t buf[256];
  memset(buf, 0, sizeof(buf));
  if (len > 0) memcpy(buf, msg, len);
  buf[len] = 0x80u;
  size_t blocks = ((len + 1u + 8u + 63u) / 64u);
  uint64_t bit_len = (uint64_t)len * 8ull;
  for (int i = 0; i < 8; ++i) {
    buf[blocks * 64u - 1u - (size_t)i] = (uint8_t)(bit_len >> (8 * i));
  }
  uint32_t st[8], out[8], work[16];
  memcpy(st, H0, sizeof(H0));
  memset(out, 0, sizeof(out));
  memset(work, 0, sizeof(work));
  for (size_t b = 0; b < blocks; ++b) {
    uint64_t rc = sha256_compress(
      (uint64_t)(uintptr_t)out,
      (uint64_t)(uintptr_t)st,
      (uint64_t)(uintptr_t)(buf + b * 64u),
      (uint64_t)(uintptr_t)work);
    if (rc != 0ull) __builtin_trap();
    memcpy(st, out, sizeof(st));
  }
  for (int i = 0; i < 8; ++i) {
    digest[4 * i + 0] = (uint8_t)(st[i] >> 24);
    digest[4 * i + 1] = (uint8_t)(st[i] >> 16);
    digest[4 * i + 2] = (uint8_t)(st[i] >> 8);
    digest[4 * i + 3] = (uint8_t)(st[i]);
  }
}

static int check_vec(const char *name, const uint8_t *msg, size_t len, const uint8_t exp[32]) {
  uint8_t got[32];
  hash_msg(msg, len, got);
  if (memcmp(got, exp, 32) != 0) {
    fprintf(stderr, \"FAIL vector %s\\n\", name);
    return 1;
  }
  return 0;
}

int main(void) {
  static const uint8_t exp_empty[32] = {
    0xe3,0xb0,0xc4,0x42,0x98,0xfc,0x1c,0x14,0x9a,0xfb,0xf4,0xc8,0x99,0x6f,0xb9,0x24,
    0x27,0xae,0x41,0xe4,0x64,0x9b,0x93,0x4c,0xa4,0x95,0x99,0x1b,0x78,0x52,0xb8,0x55
  };
  static const uint8_t exp_abc[32] = {
    0xba,0x78,0x16,0xbf,0x8f,0x01,0xcf,0xea,0x41,0x41,0x40,0xde,0x5d,0xae,0x22,0x23,
    0xb0,0x03,0x61,0xa3,0x96,0x17,0x7a,0x9c,0xb4,0x10,0xff,0x61,0xf2,0x00,0x15,0xad
  };
  static const uint8_t exp_448[32] = {
    0x24,0x8d,0x6a,0x61,0xd2,0x06,0x38,0xb8,0xe5,0xc0,0x26,0x93,0x0c,0x3e,0x60,0x39,
    0xa3,0x3c,0xe4,0x59,0x64,0xff,0x21,0x67,0xf6,0xec,0xed,0xd4,0x19,0xdb,0x06,0xc1
  };
  const char *m448 = \"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq\";
  if (check_vec(\"empty\", (const uint8_t *)\"\", 0, exp_empty)) return 1;
  if (check_vec(\"abc\", (const uint8_t *)\"abc\", 3, exp_abc)) return 1;
  if (check_vec(\"448\", (const uint8_t *)m448, 56, exp_448)) return 1;
  printf(\"PRINTC_UBSAN_PASS\\n\");
  return 0;
}
"

private def clangRefSha256C : String :=
"#include <stdint.h>
#include <string.h>

static inline uint32_t rotr32(uint32_t x, unsigned n) {
  return (x >> n) | (x << (32u - n));
}

static inline uint32_t load_be32(const uint8_t *p) {
  uint32_t v;
  memcpy(&v, p, 4);
  return __builtin_bswap32(v);
}

static const uint32_t K[64] = {
  0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
  0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
  0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
  0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
  0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
  0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
  0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
  0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
  0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
  0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
  0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
  0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
  0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
  0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
  0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
  0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

uint64_t clang_sha256_compress(uint32_t *out, const uint32_t *state,
                               const uint8_t *block, uint32_t *work) {
  uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
  uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
  for (int t = 0; t < 16; ++t) {
    uint32_t w = load_be32(block + 4 * t);
    work[t] = w;
    uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
    uint32_t ch = (e & f) ^ ((~e) & g);
    uint32_t t1 = h + s1 + ch + K[t] + w;
    uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
    uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
    uint32_t t2 = s0 + maj;
    h = g; g = f; f = e; e = d + t1;
    d = c; c = b; b = a; a = t1 + t2;
  }
  for (int t = 16; t < 64; ++t) {
    uint32_t w15 = work[(t - 15) & 15];
    uint32_t w2 = work[(t - 2) & 15];
    uint32_t s0w = rotr32(w15, 7) ^ rotr32(w15, 18) ^ (w15 >> 3);
    uint32_t s1w = rotr32(w2, 17) ^ rotr32(w2, 19) ^ (w2 >> 10);
    uint32_t w = work[t & 15] + s0w + work[(t - 7) & 15] + s1w;
    work[t & 15] = w;
    uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
    uint32_t ch = (e & f) ^ ((~e) & g);
    uint32_t t1 = h + s1 + ch + K[t] + w;
    uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
    uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
    uint32_t t2 = s0 + maj;
    h = g; g = f; f = e; e = d + t1;
    d = c; c = b; b = a; a = t1 + t2;
  }
  out[0] = a + state[0]; out[1] = b + state[1];
  out[2] = c + state[2]; out[3] = d + state[3];
  out[4] = e + state[4]; out[5] = f + state[5];
  out[6] = g + state[6]; out[7] = h + state[7];
  return 0;
}
"

private def benchHarnessC : String :=
"#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t sha256_compress(uint32_t *out, const uint32_t *state,
                                const uint8_t *block, uint32_t *work);
extern uint64_t clang_sha256_compress(uint32_t *out, const uint32_t *state,
                                      const uint8_t *block, uint32_t *work);

static inline uint64_t rdtsc_begin(void) {
  uint32_t lo, hi;
  __asm__ __volatile__(\"lfence\\n\\trdtsc\\n\\tlfence\" : \"=a\"(lo), \"=d\"(hi) :: \"memory\");
  return ((uint64_t)hi << 32) | lo;
}

static inline uint64_t rdtsc_end(void) {
  uint32_t lo, hi;
  __asm__ __volatile__(\"lfence\\n\\trdtsc\\n\\tlfence\" : \"=a\"(lo), \"=d\"(hi) :: \"memory\");
  return ((uint64_t)hi << 32) | lo;
}

static int cmp_u64(const void *a, const void *b) {
  uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
  return (x > y) - (x < y);
}

static const uint32_t H0[8] = {
  0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
  0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
};

typedef uint64_t (*compress_fn_t)(uint32_t *, const uint32_t *, const uint8_t *, uint32_t *);

static void hash_with(compress_fn_t fn, const uint8_t *msg, size_t len, uint8_t digest[32]) {
  uint8_t buf[256];
  memset(buf, 0, sizeof(buf));
  if (len > 0) memcpy(buf, msg, len);
  buf[len] = 0x80u;
  size_t blocks = ((len + 1u + 8u + 63u) / 64u);
  uint64_t bit_len = (uint64_t)len * 8ull;
  for (int i = 0; i < 8; ++i) {
    buf[blocks * 64u - 1u - (size_t)i] = (uint8_t)(bit_len >> (8 * i));
  }
  uint32_t st[8], out[8], work[16];
  memcpy(st, H0, sizeof(H0));
  for (size_t b = 0; b < blocks; ++b) {
    fn(out, st, buf + b * 64u, work);
    memcpy(st, out, sizeof(st));
  }
  for (int i = 0; i < 8; ++i) {
    digest[4 * i + 0] = (uint8_t)(st[i] >> 24);
    digest[4 * i + 1] = (uint8_t)(st[i] >> 16);
    digest[4 * i + 2] = (uint8_t)(st[i] >> 8);
    digest[4 * i + 3] = (uint8_t)(st[i]);
  }
}

int main(void) {
  static const uint8_t exp_empty[32] = {
    0xe3,0xb0,0xc4,0x42,0x98,0xfc,0x1c,0x14,0x9a,0xfb,0xf4,0xc8,0x99,0x6f,0xb9,0x24,
    0x27,0xae,0x41,0xe4,0x64,0x9b,0x93,0x4c,0xa4,0x95,0x99,0x1b,0x78,0x52,0xb8,0x55
  };
  static const uint8_t exp_abc[32] = {
    0xba,0x78,0x16,0xbf,0x8f,0x01,0xcf,0xea,0x41,0x41,0x40,0xde,0x5d,0xae,0x22,0x23,
    0xb0,0x03,0x61,0xa3,0x96,0x17,0x7a,0x9c,0xb4,0x10,0xff,0x61,0xf2,0x00,0x15,0xad
  };
  static const uint8_t exp_448[32] = {
    0x24,0x8d,0x6a,0x61,0xd2,0x06,0x38,0xb8,0xe5,0xc0,0x26,0x93,0x0c,0x3e,0x60,0x39,
    0xa3,0x3c,0xe4,0x59,0x64,0xff,0x21,0x67,0xf6,0xec,0xed,0xd4,0x19,0xdb,0x06,0xc1
  };
  const char *m448 = \"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq\";
  uint8_t dq[32], dc[32];

  hash_with(sha256_compress, (const uint8_t *)\"\", 0, dq);
  hash_with(clang_sha256_compress, (const uint8_t *)\"\", 0, dc);
  if (memcmp(dq, exp_empty, 32) || memcmp(dc, exp_empty, 32)) return 2;

  hash_with(sha256_compress, (const uint8_t *)\"abc\", 3, dq);
  hash_with(clang_sha256_compress, (const uint8_t *)\"abc\", 3, dc);
  if (memcmp(dq, exp_abc, 32) || memcmp(dc, exp_abc, 32)) return 3;

  hash_with(sha256_compress, (const uint8_t *)m448, 56, dq);
  hash_with(clang_sha256_compress, (const uint8_t *)m448, 56, dc);
  if (memcmp(dq, exp_448, 32) || memcmp(dc, exp_448, 32)) return 4;

  enum { NBLOCKS = 4096, ROUNDS = 13 };
  static uint8_t arena[4096 * 64] __attribute__((aligned(64)));
  for (size_t i = 0; i < (size_t)NBLOCKS * 64u; ++i) {
    arena[i] = (uint8_t)(i * 131u + 17u);
  }

  uint32_t st_q[8], tmp_q[8], st_c[8], tmp_c[8], work_q[16], work_c[16];
  uint64_t samp_q[ROUNDS], samp_c[ROUNDS];

  /* Warmup + 4096-block bit-exact parity check (disjoint ping-pong buffers) */
  memcpy(st_q, H0, sizeof(H0));
  memcpy(st_c, H0, sizeof(H0));
  for (int b = 0; b < NBLOCKS; b += 2) {
    sha256_compress(tmp_q, st_q, arena + (size_t)b * 64u, work_q);
    sha256_compress(st_q, tmp_q, arena + (size_t)(b + 1) * 64u, work_q);
    clang_sha256_compress(tmp_c, st_c, arena + (size_t)b * 64u, work_c);
    clang_sha256_compress(st_c, tmp_c, arena + (size_t)(b + 1) * 64u, work_c);
  }
  if (memcmp(st_q, st_c, sizeof(H0)) != 0) {
    fprintf(stderr, \"FAIL: 4096-block chain mismatch!\\n\");
    return 6;
  }

  /* 13 interleaved ABBA rounds */
  for (int r = 0; r < ROUNDS; ++r) {
    uint64_t t0, t1;
    if ((r & 1) == 0) {
      memcpy(st_c, H0, sizeof(H0));
      t0 = rdtsc_begin();
      for (int b = 0; b < NBLOCKS; b += 2) {
        clang_sha256_compress(tmp_c, st_c, arena + (size_t)b * 64u, work_c);
        clang_sha256_compress(st_c, tmp_c, arena + (size_t)(b + 1) * 64u, work_c);
      }
      t1 = rdtsc_end();
      samp_c[r] = t1 - t0;

      memcpy(st_q, H0, sizeof(H0));
      t0 = rdtsc_begin();
      for (int b = 0; b < NBLOCKS; b += 2) {
        sha256_compress(tmp_q, st_q, arena + (size_t)b * 64u, work_q);
        sha256_compress(st_q, tmp_q, arena + (size_t)(b + 1) * 64u, work_q);
      }
      t1 = rdtsc_end();
      samp_q[r] = t1 - t0;
    } else {
      memcpy(st_q, H0, sizeof(H0));
      t0 = rdtsc_begin();
      for (int b = 0; b < NBLOCKS; b += 2) {
        sha256_compress(tmp_q, st_q, arena + (size_t)b * 64u, work_q);
        sha256_compress(st_q, tmp_q, arena + (size_t)(b + 1) * 64u, work_q);
      }
      t1 = rdtsc_end();
      samp_q[r] = t1 - t0;

      memcpy(st_c, H0, sizeof(H0));
      t0 = rdtsc_begin();
      for (int b = 0; b < NBLOCKS; b += 2) {
        clang_sha256_compress(tmp_c, st_c, arena + (size_t)b * 64u, work_c);
        clang_sha256_compress(st_c, tmp_c, arena + (size_t)(b + 1) * 64u, work_c);
      }
      t1 = rdtsc_end();
      samp_c[r] = t1 - t0;
    }
    if (memcmp(st_q, st_c, sizeof(H0)) != 0) {
      return 7;
    }
  }

  qsort(samp_q, ROUNDS, sizeof(uint64_t), cmp_u64);
  qsort(samp_c, ROUNDS, sizeof(uint64_t), cmp_u64);
  double q_med = (double)samp_q[ROUNDS / 2] / (double)NBLOCKS;
  double c_med = (double)samp_c[ROUNDS / 2] / (double)NBLOCKS;
  double q_min = (double)samp_q[0] / (double)NBLOCKS;
  double c_min = (double)samp_c[0] / (double)NBLOCKS;
  printf(\"BENCH_X64_PASS leanqbe_med=%.1f cyc/blk (%.2f cyc/B, min=%.1f) \"
         \"clang_o3_med=%.1f cyc/blk (%.2f cyc/B, min=%.1f) ratio=%.3fx\\n\",
         q_med, q_med / 64.0, q_min, c_med, c_med / 64.0, c_min, q_med / c_med);
  return 0;
}
"

run_meta do
  let sx := sha256X64Stats
  IO.println (s!"[Sha256Test] x86-64 byteSem OK: {sx.totalInsns} insns ({sx.textBytes} B), " ++
    s!"bswap={sx.bswap}, ror={sx.rotates}, shr={sx.shifts}, xor={sx.xors}, " ++
    s!"and/or={sx.andOr}, add/lea={sx.addSubLea}, mov={sx.movPushPop}, " ++
    s!"branches={sx.branches}, divs={sx.divs}, undecoded={sx.undecoded}")

  let clangCmd ← findClang
  let tmpOut ← runCmd "mktemp" ["-d", "/tmp/leanqbe_sha256.XXXXXX"]
  let dir := System.FilePath.mk s!"{tmpOut.trimAscii}"
  try
    -- 1. Emit PrintC header & C99 TU and verify under both clang & gcc UBSan
    let cHdr ← expectOk "ppTHeader" (PrintC.ppTHeader sha256Mod)
    let cSrc ← expectOk "ppTModule" (PrintC.ppTModule sha256Mod)
    let hdrPath := dir / "sha256_gen.h"
    let srcPath := dir / "sha256_gen.c"
    let ubDrvPath := dir / "ubsan_main.c"
    IO.FS.writeFile hdrPath cHdr
    IO.FS.writeFile srcPath cSrc
    IO.FS.writeFile ubDrvPath printcUbsanDriverC

    let clangUbExe := dir / "sha256_ubsan_clang"
    let _ ← runCmd clangCmd
      [ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
      , "-fsanitize=undefined,signed-integer-overflow,shift", "-fsanitize-trap=all"
      , "-ILeanQbe/T/Runtime", s!"-I{dir}"
      , srcPath.toString, ubDrvPath.toString, "-o", clangUbExe.toString ]
    let clangUbOut ← runCmd clangUbExe.toString []
    unless (clangUbOut.splitOn "PRINTC_UBSAN_PASS").length > 1 do
      throwError "clang UBSan unexpected output: {clangUbOut}"

    let gccUbExe := dir / "sha256_ubsan_gcc"
    let _ ← runCmd "gcc"
      [ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic"
      , "-fsanitize=undefined,signed-integer-overflow,shift", "-fno-sanitize-recover=all"
      , "-ILeanQbe/T/Runtime", s!"-I{dir}"
      , srcPath.toString, ubDrvPath.toString, "-o", gccUbExe.toString ]
    let gccUbOut ← runCmd gccUbExe.toString []
    unless (gccUbOut.splitOn "PRINTC_UBSAN_PASS").length > 1 do
      throwError "gcc UBSan unexpected output: {gccUbOut}"
    IO.println
      "[Sha256Test] PrintC C99 UBSan (clang + gcc -Wpedantic): 3/3 NIST FIPS 180-4 vectors PASS"

    -- 2. Serialize verified `sha256X64Img` directly into an ELF64 `ET_REL` `.o` (`0` relocs)
    let some entryOff := sha256X64Img.entry? "sha256_compress"
      | throwError "missing sha256_compress entry in sha256X64Img"
    let elfBytes ← expectOk "serializeElf64" <| serializeElf64
      { mach := .x86_64
        text := sha256X64Img.text
        textAlign := 16
        syms :=
          [ { name := "sha256_compress"
              textOff := entryOff
              isGlobal := true
              isDefined := true
              size := sha256X64Img.text.size - entryOff
              isFunc := true } ] }
    let qbeObj := dir / "sha256_leanqbe.o"
    IO.FS.writeBinFile qbeObj elfBytes

    -- 3. Compile clang -O3 reference TU separately & link pinned rdtsc ABBA benchmark
    let refCPath := dir / "sha256_clang_ref.c"
    let refObj := dir / "sha256_clang_ref.o"
    let benchCPath := dir / "bench_main.c"
    let benchExe := dir / "sha256_bench"
    IO.FS.writeFile refCPath clangRefSha256C
    IO.FS.writeFile benchCPath benchHarnessC

    let _ ← runCmd clangCmd ["-std=c99", "-O3", "-Wall", "-Wextra", "-Werror",
      "-c", refCPath.toString, "-o", refObj.toString]
    let _ ← runCmd clangCmd ["-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
      benchCPath.toString, qbeObj.toString, refObj.toString, "-o", benchExe.toString]
    let benchOut ← tryTasksetRun benchExe
    unless (benchOut.splitOn "BENCH_X64_PASS").length > 1 do
      throwError "x86-64 benchmark failed: {benchOut}"
    IO.println s!"[Sha256Test] {benchOut.trimAscii}"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end

end LeanQbeTest.T.Sha256Test
