module

import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Driver
import LeanQbe.T.PrintC
import LeanQbe.T.Examples.Crypto.Blake3.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.MainCertInline
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import LeanQbe.T.Driver
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Examples.Crypto.Blake3.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed x86-64 `byteSem` Realization, Test Vectors, UBSan, & Cycles/Block Benchmark (`Blake3Test`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
1. `blake3X64Cert` & `blake3X64Img`: verified SysV x86-64 compiler certificate and `Nat`-literal
   machine image (`x64_native_image`) decoded against the `292` verbatim Intel XED blocks.
2. `blake3X64Real : Realization Amd64.Native.byteSem blake3Unit`: closed host-free x86-64
   `byteSem` realization + `blake3_x64_spec`, `blake3_x64_consistent`, `blake3_x64_exists_returns`,
   and official BLAKE3 vector `byteSem` theorems (empty `""`, `"abc"`, 64-byte `[0..63]`, 65-byte
   2-block `CHUNK_START` -> `CHUNK_END | ROOT`).
3. Kernel-checked x86-64 machine-code straight-line constant-time & BMI2 `rorx` audit
   (`0` `jcc`, `0` `jmp`, `0` `call`, `0` `div`/`idiv`, `224` BMI2 `rorx` 32-bit rotates).
4. `#assert_std3` + `collectAxioms` audits across `Spec`, `Program`, `Proofs`, `Cert`,
   `FastInterp` (`Verified6`), and `blake3X64Real`.
5. Live multi-pipeline differential verification & bare-metal benchmark:
   - `FastInterp` (`Verified6`, `V.slotAlloc.fuse`, `V.pack64`) on all official BLAKE3 vectors
     (empty, 1B, `"abc"`, 64B, 65B 2-block chunk, `PARENT`, `KEYED_HASH`, `DERIVE_KEY_*`, 64-bit
     `counter > 2^32`).
   - `PrintC` C99 under UBSan (`clang -fsanitize=undefined -fsanitize-trap=all` and
     `gcc -fsanitize=undefined -fno-sanitize-recover=all`).
   - Direct bare-metal execution of the exact `byteSem`-proved `blake3X64Img.text` machine bytes
     with SysV callee-saved register canary verification, `+1`-byte unaligned buffer checks, and
     pinned physical-core `rdtsc`+`lfence` cycles/block & cycles/byte vs `clang -O3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Blake3Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.Crypto.Blake3 LeanQbe.T.Examples.Crypto.Blake3.Spec
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Closed x86-64 `Realization byteSem blake3Unit` -/

open scoped LeanQbe.T in
inline_mod! blake3FlatMod blake3Unit.mod (InlinePolicy.const 0)

private theorem blake3FlatMod_bodyEnv_ok : ModuleOk blake3Unit.bodyEnv blake3FlatMod := by
  rw [blake3FlatMod.eq]
  exact Module.optInlinePolicy_ok (InlinePolicy.const 0) blake3Unit.bodyEnv_ok

private noncomputable def blake3FlatUnit : QbeUnit :=
  ⟨blake3FlatMod, blake3Unit.bodyEnv, blake3FlatMod_bodyEnv_ok⟩

private theorem blake3Flat_sigs_eq :
    blake3FlatMod.fns.map Fn.sig = blake3Unit.mod.fns.map Fn.sig := by
  have hs : blake3FlatMod.sigs = blake3Unit.mod.sigs := by
    rw [blake3FlatMod.eq]
    exact Module.optInlinePolicy_sigs _ _
  have he1 : blake3FlatMod.externs = [] := by
    rw [blake3FlatMod.eq]; rfl
  have he2 : blake3Unit.mod.externs = [] := rfl
  unfold Module.sigs at hs
  rw [he1, he2, List.map_nil, List.append_nil, List.append_nil] at hs
  exact hs

private theorem blake3Flat_of_callSpec {fn : Sym} {abi : NativeAbi} {dom : NativeDom}
    {post : NativePost} (h : QbeCallSpec blake3Unit fn abi dom post) :
    QbeCallSpec blake3FlatUnit fn abi dom post := by
  rcases h.toIn with ⟨hsig, hsw, hwf, hΓ⟩
  have hmem : (fn, nativeSig abi.args.toList, [i64]) ∈ blake3FlatMod.fns.map Fn.sig := by
    rw [blake3Flat_sigs_eq]
    exact List.mem_map.mpr hsig
  exact QbeCallSpec.ofIn (U := blake3FlatUnit) ⟨List.mem_map.mp hmem, hsw, hwf, hΓ⟩

open scoped LeanQbe.T in
linked_seg_cert! blake3X64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean blake3FlatMod
  (hints := live) (chunkSize := 1) (compile := false)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image blake3X64Img := blake3X64Cert.code
  exports ["blake3_compress"]

theorem blake3_x64_abiClean : abiClean blake3X64Cert.code = true := by
  t_kernel_rfl

theorem blake3_x64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + blake3X64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (blake3X64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck blake3X64Img.check base).prog = true
  rw [(checkImage_loaded blake3X64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def blake3X64RealRaw : Realization byteSem blake3FlatUnit :=
  realizeLinked blake3FlatUnit blake3X64Cert (by decide)
    blake3X64Img ["blake3_compress"]
    (ImageOk.of_checkValidNat blake3X64Img.valid)
    blake3X64Img.hostOf blake3X64Img.loaded
    blake3_x64_abiClean blake3_x64_noBareRelLabel

theorem blake3X64Real_lift :
    ∀ {fn abi dom post}, fn ∈ (["blake3_compress"] : List Sym) →
      QbeCallSpec blake3Unit fn abi dom post →
        blake3X64Img.Spec byteSem dom fn abi post :=
  fun hmem hspec => blake3X64RealRaw.lift hmem (blake3Flat_of_callSpec hspec)

/-- Closed host-free SysV x86-64 `byteSem` realization of `blake3Unit` (`<= std3`). -/
@[native_realization] noncomputable def blake3X64Real : Realization byteSem blake3Unit :=
  Realization.mk blake3X64Img ["blake3_compress"] blake3X64Real_lift

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `blake3_compress`. -/
theorem blake3_x64_spec :
    blake3X64Img.Spec byteSem blake3Dom "blake3_compress" blake3Abi blake3Post :=
  blake3_realization_spec blake3X64Real List.mem_cons_self

theorem blake3_x64_consistent {cvB blkB mtB : List UInt8}
    (hcv : cvB.length = 32) (hblk : blkB.length = 64) (hmt : mtB.length = 16) :
    ¬ QbeCallSpec blake3Unit "blake3_compress" blake3Abi blake3Dom (fun _ _ => False) :=
  blake3_realization_consistent blake3X64Real List.mem_cons_self hcv hblk hmt

theorem blake3_x64_exists_returns {cvB blkB mtB : List UInt8}
    (hcv : cvB.length = 32) (hblk : blkB.length = 64) (hmt : mtB.length = 16) :
    ∃ obs, blake3X64Img.Returns byteSem "blake3_compress" blake3Abi #[cvB, blkB, mtB] obs ∧
      blake3Proc.Returns #[cvB, blkB, mtB] obs ∧
      obs.rc = 0#64 ∧ obs.outs.size = 1 ∧
      obs.outs[0]! = compressBytes cvB blkB mtB :=
  blake3_realization_exists_returns blake3X64Real List.mem_cons_self hcv hblk hmt

theorem blake3_x64_empty_vector :
    ∃ obs, blake3X64Img.Returns byteSem "blake3_compress" blake3Abi (singleBlockInputs []) obs ∧
      obs.rc = 0#64 ∧ obs.outs[0]! = blake3_empty_expected64 :=
  blake3_realization_empty_vector blake3X64Real List.mem_cons_self

theorem blake3_x64_abc_vector :
    ∃ obs, blake3X64Img.Returns byteSem "blake3_compress" blake3Abi
        (singleBlockInputs abcBytes) obs ∧
      obs.rc = 0#64 ∧ obs.outs[0]! = blake3_abc_expected64 :=
  blake3_realization_abc_vector blake3X64Real List.mem_cons_self

theorem blake3_x64_len64_vector :
    ∃ obs, blake3X64Img.Returns byteSem "blake3_compress" blake3Abi
        (singleBlockInputs blockSeq64) obs ∧
      obs.rc = 0#64 ∧ obs.outs[0]! = blake3_len64_expected64 :=
  blake3_realization_len64_vector blake3X64Real List.mem_cons_self

theorem blake3_x64_len65_chained :
    let cv0 := wordsToLEBytes ivCV.toList
    let mt0 := wordsToLEBytes (Meta.ofU64 0#64 64#32 CHUNK_START).toList
    let mt1 := wordsToLEBytes (Meta.ofU64 0#64 1#32 (CHUNK_END ||| ROOT)).toList
    ∃ obs0 obs1,
      blake3X64Img.Returns byteSem "blake3_compress" blake3Abi #[cv0, blockSeq64, mt0] obs0 ∧
      blake3X64Img.Returns byteSem "blake3_compress" blake3Abi
        #[(obs0.outs[0]!).take 32, padBlock [64], mt1] obs1 ∧
      obs0.rc = 0#64 ∧ obs1.rc = 0#64 ∧
      (obs1.outs[0]!).take 32 = blake3_len65_expected32 :=
  blake3_realization_len65_chained blake3X64Real List.mem_cons_self

/-! ## 2. Kernel-Checked x86-64 Machine-Code Straight-Line CT & BMI2 `rorx` Audit -/

/-- Rejects all conditional branches, jumps, calls, and variable-latency divisions. -/
def x64OpCtStraight {w : Width} : Operation w → Bool
  | .jcc .. | .jmp .. | .call .. | .div .. | .idiv .. => false
  | op => opClean op

def x64DirCtStraight : X64Dir → Bool
  | .instr (.regular _ _ op) => x64OpCtStraight op
  | .instr (.avx _ _ op) => avxOpClean op
  | .label _ => true
  | .byteArray _ | .word _ _ => false

def x64ProgCtStraight : List X64Dir → Bool
  | [] => true
  | d :: ds => x64DirCtStraight d && x64ProgCtStraight ds

def countX64Rorx : List X64Dir → Nat
  | [] => 0
  | .instr (.regular _ _ (.rorx ..)) :: ds => 1 + countX64Rorx ds
  | _ :: ds => countX64Rorx ds

/-- Compiled SysV x86-64 `blake3_compress` is 100% straight-line (`0` `jcc`, `0` `jmp`, `0` `call`,
`0` `div`/`idiv`, `<= std3`). -/
theorem blake3_x64_ctStraight : x64ProgCtStraight blake3X64Cert.code = true := by
  t_kernel_rfl

/-- Compiled SysV x86-64 `blake3_compress` emits `224` (`7 * 8 * 4`) single-instruction BMI2
`rorx` 32-bit right rotations (`<= std3`). -/
theorem blake3_x64_rorx_224 : countX64Rorx blake3X64Cert.code = 224 := by
  t_kernel_rfl

/-! ## 3. Strict `<= std3` Axiom Audits -/

#assert_std3 blake3Compress_correct
#assert_std3 blake3Compress_isCT
#assert_std3 blake3Compress_noninterference
#assert_std3 blake3Compress_functional_and_ct
#assert_std3 blake3_moduleOk
#assert_std3 blake3Fi_moduleOk
#assert_std3 blake3_callSpec
#assert_std3 blake3Proc
#assert_std3 blake3_spec6At
#assert_std3 blake3X64Real
#assert_std3 blake3_x64_spec
#assert_std3 blake3_x64_abiClean
#assert_std3 blake3_x64_noBareRelLabel
#assert_std3 blake3_x64_consistent
#assert_std3 blake3_x64_exists_returns
#assert_std3 blake3_x64_empty_vector
#assert_std3 blake3_x64_abc_vector
#assert_std3 blake3_x64_len64_vector
#assert_std3 blake3_x64_len65_chained
#assert_std3 blake3_x64_ctStraight
#assert_std3 blake3_x64_rorx_224

run_meta do
  for thm in [``blake3Verified6, ``blake3_fastinterp_eq_spec] do
    for ax in ← Lean.collectAxioms thm do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom outside std3: {ax}"

/-! ## 4. Official BLAKE3 Vectors via `FastInterp`, `PrintC` UBSan, & Native x86-64 Benchmark -/

section ParityAndBench

private meta def hexOfList (bs : List UInt8) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut out := ""
  for b in bs do
    let n := b.toNat
    out := out.push digits[n / 16]! |>.push digits[n % 16]!
  pure out

private meta def runFiCompress {P : Prog} (hC : FastInterp.compile blake3FiModule = .ok P)
    (pp : PackedProg) (cvB blkB mtB : List UInt8) : IO (List UInt8) := do
  let V : Verified6 := blake3Verified6 hC
  let blkBA : ByteArray := ⟨blkB.toArray⟩
  let ctxBA : ByteArray := ⟨(cvB ++ mtB).toArray⟩
  if hPre : blkBA.data.toList.length = 64 ∧ ctxBA.data.toList.length = 48 ∧ 64 = 64 then
    if hFit : blkBA.size + ctxBA.size + 64 < USize.size then
      let r1 := runFastInterp V blkBA ctxBA 64 hPre hFit
      let r2 := runFastInterpPacked V pp blkBA ctxBA 64 hPre hFit
      if r1.1 != 1 || r2.1 != 1 || r1.2 != r2.2 then
        throw <| IO.userError "FastInterp vs FastInterpPacked mismatch"
      pure r2.2.data.toList
    else
      throw <| IO.userError "FastInterp buffer size exceeds USize"
  else
    throw <| IO.userError s!"Blake3FiPre failed: blk={blkB.length}, ctx={(cvB ++ mtB).length}"

private meta def emitVerifiedImgAsm (img : CodeImage) (off : Nat) : String := Id.run do
  let mut s := ".text\n.globl img_blake3_compress\n.p2align 4\n"
  if off == 0 then
    s := s ++ "img_blake3_compress:\n"
  for i in [:img.text.size] do
    if i != 0 && i == off then
      s := s ++ "img_blake3_compress:\n"
    let b := img.text.get! i
    s := s ++ s!".byte {b.toNat}\n"
  -- SysV callee-saved register canary wrapper around `img_blake3_compress`:
  s := s ++
    ".globl canary_img_blake3_compress\n" ++
    ".p2align 4\n" ++
    "canary_img_blake3_compress:\n" ++
    "  pushq %rbx\n" ++
    "  pushq %rbp\n" ++
    "  pushq %r12\n" ++
    "  pushq %r13\n" ++
    "  pushq %r14\n" ++
    "  pushq %r15\n" ++
    "  subq $8, %rsp\n" ++
    "  movabsq $0x1122334455667788, %rbx\n" ++
    "  movabsq $0x99aabbccddeeff01, %rbp\n" ++
    "  movabsq $0x23456789abcdef02, %r12\n" ++
    "  movabsq $0xfedcba9876543213, %r13\n" ++
    "  movabsq $0x0f1e2d3c4b5a6974, %r14\n" ++
    "  movabsq $0x8796a5b4c3d2e1f5, %r15\n" ++
    "  callq img_blake3_compress\n" ++
    "  movabsq $0x1122334455667788, %r8\n" ++
    "  cmpq %r8, %rbx\n  jne .Lcanary_fail\n" ++
    "  movabsq $0x99aabbccddeeff01, %r8\n" ++
    "  cmpq %r8, %rbp\n  jne .Lcanary_fail\n" ++
    "  movabsq $0x23456789abcdef02, %r8\n" ++
    "  cmpq %r8, %r12\n  jne .Lcanary_fail\n" ++
    "  movabsq $0xfedcba9876543213, %r8\n" ++
    "  cmpq %r8, %r13\n  jne .Lcanary_fail\n" ++
    "  movabsq $0x0f1e2d3c4b5a6974, %r8\n" ++
    "  cmpq %r8, %r14\n  jne .Lcanary_fail\n" ++
    "  movabsq $0x8796a5b4c3d2e1f5, %r8\n" ++
    "  cmpq %r8, %r15\n  jne .Lcanary_fail\n" ++
    "  addq $8, %rsp\n" ++
    "  popq %r15\n  popq %r14\n  popq %r13\n  popq %r12\n  popq %rbp\n  popq %rbx\n" ++
    "  retq\n" ++
    ".Lcanary_fail:\n" ++
    "  movq $99, %rax\n" ++
    "  addq $8, %rsp\n" ++
    "  popq %r15\n  popq %r14\n  popq %r13\n  popq %r12\n  popq %rbp\n  popq %rbx\n" ++
    "  retq\n"
  pure s

private meta def ubsanAndBenchDriverC : String :=
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <string.h>\n" ++
  "extern uint64_t c0_blake3_compress(uint64_t out, uint64_t cv, uint64_t blk, uint64_t mt);\n" ++
  "#ifdef WITH_NATIVE\n" ++
  "extern uint64_t img_blake3_compress(void *out, const void *cv, const void *blk,\n" ++
  "                                    const void *mt);\n" ++
  "extern uint64_t canary_img_blake3_compress(void *out, const void *cv, const void *blk,\n" ++
  "                                           const void *mt);\n" ++
  "#endif\n" ++
  "static inline uint32_t rotr32(uint32_t x, uint32_t n) {\n" ++
  "  return (x >> n) | (x << (32U - n));\n" ++
  "}\n" ++
  "static inline void g(uint32_t *s, int a, int b, int c, int d,\n" ++
  "                     uint32_t mx, uint32_t my) {\n" ++
  "  s[a] = s[a] + s[b] + mx; s[d] = rotr32(s[d] ^ s[a], 16);\n" ++
  "  s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 12);\n" ++
  "  s[a] = s[a] + s[b] + my; s[d] = rotr32(s[d] ^ s[a], 8);\n" ++
  "  s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 7);\n" ++
  "}\n" ++
  "static const uint8_t PERM[7][16] = {\n" ++
  "  {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15},\n" ++
  "  {2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8},\n" ++
  "  {3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1},\n" ++
  "  {10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6},\n" ++
  "  {12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4},\n" ++
  "  {9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7},\n" ++
  "  {11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13}\n" ++
  "};\n" ++
  "static uint32_t load32_le(const uint8_t *p) {\n" ++
  "  uint32_t w = 0; memcpy(&w, p, 4); return w;\n" ++
  "}\n" ++
  "static void store32_le(uint8_t *p, uint32_t w) { memcpy(p, &w, 4); }\n" ++
  "__attribute__((noinline))\n" ++
  "uint64_t ref_blake3_compress(void * restrict outP, const void * restrict cvP,\n" ++
  "                             const void * restrict blkP, const void * restrict mtP) {\n" ++
  "  const uint8_t *cvB = (const uint8_t *)cvP;\n" ++
  "  const uint8_t *blkB = (const uint8_t *)blkP;\n" ++
  "  const uint8_t *mtB = (const uint8_t *)mtP;\n" ++
  "  uint8_t *outB = (uint8_t *)outP;\n" ++
  "  uint32_t cv[8], m[16], mt[4];\n" ++
  "  for (int i = 0; i < 8; ++i) cv[i] = load32_le(cvB + 4 * i);\n" ++
  "  for (int i = 0; i < 16; ++i) m[i] = load32_le(blkB + 4 * i);\n" ++
  "  for (int i = 0; i < 4; ++i) mt[i] = load32_le(mtB + 4 * i);\n" ++
  "  uint32_t s[16] = {\n" ++
  "    cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],\n" ++
  "    0x6A09E667U, 0xBB67AE85U, 0x3C6EF372U, 0xA54FF53AU,\n" ++
  "    mt[0], mt[1], mt[2], mt[3]\n" ++
  "  };\n" ++
  "  for (int r = 0; r < 7; ++r) {\n" ++
  "    const uint8_t *p = PERM[r];\n" ++
  "    g(s,0,4,8,12, m[p[0]], m[p[1]]); g(s,1,5,9,13, m[p[2]], m[p[3]]);\n" ++
  "    g(s,2,6,10,14,m[p[4]], m[p[5]]); g(s,3,7,11,15,m[p[6]], m[p[7]]);\n" ++
  "    g(s,0,5,10,15,m[p[8]], m[p[9]]); g(s,1,6,11,12,m[p[10]],m[p[11]]);\n" ++
  "    g(s,2,7,8,13, m[p[12]],m[p[13]]);g(s,3,4,9,14, m[p[14]],m[p[15]]);\n" ++
  "  }\n" ++
  "  for (int i = 0; i < 8; ++i) {\n" ++
  "    store32_le(outB + 4 * i,       s[i] ^ s[i + 8]);\n" ++
  "    store32_le(outB + 4 * (i + 8), s[i + 8] ^ cv[i]);\n" ++
  "  }\n" ++
  "  return 0;\n" ++
  "}\n" ++
  "#ifdef WITH_NATIVE\n" ++
  "static inline uint64_t rdtsc_fenced(void) {\n" ++
  "  uint32_t lo, hi;\n" ++
  "  __asm__ volatile(\"lfence\\n\\trdtsc\\n\\tlfence\"\n" ++
  "                   : \"=a\"(lo), \"=d\"(hi) :: \"memory\");\n" ++
  "  return ((uint64_t)hi << 32) | lo;\n" ++
  "}\n" ++
  "#endif\n" ++
  "static void print_hex(const char *tag, const uint8_t *b, size_t n) {\n" ++
  "  printf(\"%s=\", tag);\n" ++
  "  for (size_t i = 0; i < n; ++i) printf(\"%02x\", b[i]);\n" ++
  "  printf(\"\\n\");\n" ++
  "}\n" ++
  "static int check_case(const uint8_t *cv, const uint8_t *blk, const uint8_t *mt,\n" ++
  "                      uint8_t *out_out) {\n" ++
  "  uint8_t o_ref[64] = {0}, o_c0[64] = {0};\n" ++
  "  ref_blake3_compress(o_ref, cv, blk, mt);\n" ++
  "  if (c0_blake3_compress((uint64_t)o_c0, (uint64_t)cv, (uint64_t)blk,\n" ++
  "                         (uint64_t)mt) != 0) return 10;\n" ++
  "  if (memcmp(o_ref, o_c0, 64) != 0) return 11;\n" ++
  "#ifdef WITH_NATIVE\n" ++
  "  /* Exercise +1-byte unaligned buffers + SysV callee-saved canary check! */\n" ++
  "  uint8_t u_out[65] = {0}, u_cv[33] = {0}, u_blk[65] = {0}, u_mt[17] = {0};\n" ++
  "  memcpy(u_cv + 1, cv, 32); memcpy(u_blk + 1, blk, 64); memcpy(u_mt + 1, mt, 16);\n" ++
  "  if (canary_img_blake3_compress(u_out + 1, u_cv + 1, u_blk + 1, u_mt + 1) != 0) return 12;\n" ++
  "  if (memcmp(o_ref, u_out + 1, 64) != 0) return 13;\n" ++
  "#endif\n" ++
  "  memcpy(out_out, o_c0, 64);\n" ++
  "  return 0;\n" ++
  "}\n" ++
  "int main(void) {\n" ++
  "  const uint32_t IV[8] = {\n" ++
  "    0x6A09E667U, 0xBB67AE85U, 0x3C6EF372U, 0xA54FF53AU,\n" ++
  "    0x510E527FU, 0x9B05688CU, 0x1F83D9ABU, 0x5BE0CD19U\n" ++
  "  };\n" ++
  "  uint8_t ivB[32]; for (int i = 0; i < 8; ++i) store32_le(ivB + 4 * i, IV[i]);\n" ++
  "  uint8_t blk[64], mt[16], out[64];\n" ++
  "  int rc;\n" ++
  "  /* 1. Empty input */\n" ++
  "  memset(blk, 0, 64);\n" ++
  "  store32_le(mt, 0); store32_le(mt + 4, 0); store32_le(mt + 8, 0); store32_le(mt + 12, 11);\n" ++
  "  if ((rc = check_case(ivB, blk, mt, out)) != 0) return rc;\n" ++
  "  print_hex(\"EMPTY64\", out, 64);\n" ++
  "  /* 2. 1-byte [0x00] */\n" ++
  "  store32_le(mt + 8, 1);\n" ++
  "  if ((rc = check_case(ivB, blk, mt, out)) != 0) return rc;\n" ++
  "  print_hex(\"LEN1_32\", out, 32);\n" ++
  "  /* 3. \"abc\" */\n" ++
  "  blk[0] = 0x61; blk[1] = 0x62; blk[2] = 0x63;\n" ++
  "  store32_le(mt + 8, 3);\n" ++
  "  if ((rc = check_case(ivB, blk, mt, out)) != 0) return rc;\n" ++
  "  print_hex(\"ABC64\", out, 64);\n" ++
  "  /* 4. 64-byte [0..63] */\n" ++
  "  for (int i = 0; i < 64; ++i) blk[i] = (uint8_t)i;\n" ++
  "  store32_le(mt + 8, 64);\n" ++
  "  if ((rc = check_case(ivB, blk, mt, out)) != 0) return rc;\n" ++
  "  print_hex(\"LEN64_64\", out, 64);\n" ++
  "  /* 5. 65-byte 2-block chunk (CHUNK_START=1 -> CHUNK_END|ROOT=10) */\n" ++
  "  uint8_t out0[64], blk1[64] = {0};\n" ++
  "  store32_le(mt + 8, 64); store32_le(mt + 12, 1);\n" ++
  "  if ((rc = check_case(ivB, blk, mt, out0)) != 0) return rc;\n" ++
  "  blk1[0] = 64; store32_le(mt + 8, 1); store32_le(mt + 12, 10);\n" ++
  "  if ((rc = check_case(out0, blk1, mt, out)) != 0) return rc;\n" ++
  "  print_hex(\"LEN65_32\", out, 32);\n" ++
  "  /* 6. Extended flags (KEYED_HASH|...|ROOT = 27) & 64-bit counter > 2^32 */\n" ++
  "  store32_le(mt, 0x89ABCDEFU); store32_le(mt + 4, 0x01234567U);\n" ++
  "  store32_le(mt + 8, 64); store32_le(mt + 12, 27);\n" ++
  "  if ((rc = check_case(out0, blk, mt, out)) != 0) return rc;\n" ++
  "  print_hex(\"HI_CTR64\", out, 64);\n" ++
  "#ifdef WITH_NATIVE\n" ++
  "  __attribute__((aligned(64))) uint8_t b_a1[64], b_b1[64], b_a2[64], b_b2[64];\n" ++
  "  __attribute__((aligned(64))) uint8_t b_blk[64], b_mt[16];\n" ++
  "  memcpy(b_a1, ivB, 32); memset(b_a1 + 32, 0, 32); memset(b_b1, 0, 64);\n" ++
  "  memcpy(b_a2, ivB, 32); memset(b_a2 + 32, 0, 32); memset(b_b2, 0, 64);\n" ++
  "  memcpy(b_blk, blk, 64); memcpy(b_mt, mt, 16);\n" ++
  "  const int WARM = 4000, N = 80000;\n" ++
  "  for (int i = 0; i < WARM; i += 2) {\n" ++
  "    img_blake3_compress(b_b1, b_a1, b_blk, b_mt);\n" ++
  "    img_blake3_compress(b_a1, b_b1, b_blk, b_mt);\n" ++
  "    ref_blake3_compress(b_b2, b_a2, b_blk, b_mt);\n" ++
  "    ref_blake3_compress(b_a2, b_b2, b_blk, b_mt);\n" ++
  "  }\n" ++
  "  if (memcmp(b_a1, b_a2, 64) != 0 || memcmp(b_b1, b_b2, 64) != 0) return 20;\n" ++
  "  uint64_t best_img = ~0ULL, best_cl = ~0ULL;\n" ++
  "  for (int rep = 0; rep < 7; ++rep) {\n" ++
  "    uint64_t t0 = rdtsc_fenced();\n" ++
  "    for (int i = 0; i < N; i += 2) {\n" ++
  "      img_blake3_compress(b_b1, b_a1, b_blk, b_mt);\n" ++
  "      img_blake3_compress(b_a1, b_b1, b_blk, b_mt);\n" ++
  "    }\n" ++
  "    uint64_t d1 = rdtsc_fenced() - t0;\n" ++
  "    if (d1 < best_img) best_img = d1;\n" ++
  "    uint64_t t1 = rdtsc_fenced();\n" ++
  "    for (int i = 0; i < N; i += 2) {\n" ++
  "      ref_blake3_compress(b_b2, b_a2, b_blk, b_mt);\n" ++
  "      ref_blake3_compress(b_a2, b_b2, b_blk, b_mt);\n" ++
  "    }\n" ++
  "    uint64_t d2 = rdtsc_fenced() - t1;\n" ++
  "    if (d2 < best_cl) best_cl = d2;\n" ++
  "  }\n" ++
  "  if (memcmp(b_a1, b_a2, 64) != 0 || memcmp(b_b1, b_b2, 64) != 0) return 21;\n" ++
  "  printf(\"BENCH_IMG_CYC_BLK=%.2f\\nBENCH_IMG_CPB=%.2f\\n\", (double)best_img / N,\n" ++
  "         (double)best_img / (N * 64.0));\n" ++
  "  printf(\"BENCH_CLANG_O3_CYC_BLK=%.2f\\nBENCH_CLANG_O3_CPB=%.2f\\n\", (double)best_cl / N,\n" ++
  "         (double)best_cl / (N * 64.0));\n" ++
  "#endif\n" ++
  "  return 0;\n" ++
  "}\n"

private meta def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let res ← IO.Process.output { cmd := cmd, args := args }
  if res.exitCode != 0 then
    let msg := s!"{cmd} {args.toList} failed ({res.exitCode}):\n{res.stderr}\n{res.stdout}"
    throw <| IO.userError msg
  pure res.stdout

private meta def clangIncludeArgs : IO (Array String) := do
  for cand in ["/usr/lib/gcc/x86_64-linux-gnu/15/include",
               "/usr/lib/gcc/x86_64-linux-gnu/14/include",
               "/usr/lib/gcc/x86_64-linux-gnu/13/include",
               "/usr/lib/gcc/x86_64-linux-gnu/12/include"] do
    if ← System.FilePath.pathExists cand then
      return #["-isystem", cand]
  return #[]

#eval show IO Unit from do
  -- 1. Fuel-free `FastInterp` (`Verified6`, `SlotAlloc` + `Fuse` + `Pack64`) on all vectors:
  let ivB := wordsToLEBytes ivCV.toList
  let mkMt (ctr : BitVec 64) (blen flags : Word) : List UInt8 :=
    wordsToLEBytes (Meta.ofU64 ctr blen flags).toList
  let allRoot := CHUNK_START ||| CHUNK_END ||| ROOT
  let hiCtr : BitVec 64 := 0x0123456789ABCDEF#64
  let keyedRoot : Word := KEYED_HASH ||| allRoot
  let specHiCtr ← match hC : FastInterp.compile blake3FiModule with
    | .error e => throw <| IO.userError s!"FastInterp.compile failed: {repr e}"
    | .ok _ => do
      let V : Verified6 := blake3Verified6 hC
      let pp := V.pack64

      let fiEmpty ← runFiCompress hC pp ivB (padBlock []) (mkMt 0#64 0#32 allRoot)
      if fiEmpty != blake3_empty_expected64 then
        throw <| IO.userError "FastInterp empty vector mismatch"

      let fiLen1 ← runFiCompress hC pp ivB (padBlock [0]) (mkMt 0#64 1#32 allRoot)
      if fiLen1.take 32 != blake3_len1_expected32 then
        throw <| IO.userError "FastInterp 1-byte vector mismatch"

      let fiAbc ← runFiCompress hC pp ivB (padBlock abcBytes) (mkMt 0#64 3#32 allRoot)
      if fiAbc != blake3_abc_expected64 then
        throw <| IO.userError "FastInterp abc vector mismatch"

      let fiLen64 ← runFiCompress hC pp ivB blockSeq64 (mkMt 0#64 64#32 allRoot)
      if fiLen64 != blake3_len64_expected64 then
        throw <| IO.userError "FastInterp 64-byte vector mismatch"

      let fiCh0 ← runFiCompress hC pp ivB blockSeq64 (mkMt 0#64 64#32 CHUNK_START)
      let fiCh1 ← runFiCompress hC pp (fiCh0.take 32) (padBlock [64])
        (mkMt 0#64 1#32 (CHUNK_END ||| ROOT))
      if fiCh1.take 32 != blake3_len65_expected32 then
        throw <| IO.userError "FastInterp 65-byte chained vector mismatch"

      let fiHiCtr ← runFiCompress hC pp (fiCh0.take 32) blockSeq64 (mkMt hiCtr 64#32 keyedRoot)
      let expHiCtr := compressBytes (fiCh0.take 32) blockSeq64 (mkMt hiCtr 64#32 keyedRoot)
      if fiHiCtr != expHiCtr then
        throw <| IO.userError "FastInterp 64-bit counter / KEYED_HASH vector mismatch"

      -- Also test `PARENT`, `DERIVE_KEY_CONTEXT`, and `DERIVE_KEY_MATERIAL` flag modes:
      for flg in [PARENT ||| ROOT, DERIVE_KEY_CONTEXT ||| allRoot,
          DERIVE_KEY_MATERIAL ||| allRoot] do
        let got ← runFiCompress hC pp ivB blockSeq64 (mkMt 7#64 64#32 flg)
        let exp := compressBytes ivB blockSeq64 (mkMt 7#64 64#32 flg)
        if got != exp then
          throw <| IO.userError s!"FastInterp flag mode {flg} mismatch"
      pure expHiCtr

  -- 2. `PrintC` C99 UBSan (`clang` trap UBSan + `gcc` standalone UBSan) &
  -- 3. Native `blake3X64Img.text` (`byteSem`-verified bytes) pinned cycles/block vs `clang -O3`:
  let c0Src ← match PrintC.ppModulePrefixed "c0_" blake3Module.fns with
    | .ok src => pure src
    | .error e => throw <| IO.userError s!"PrintC failed: {e}"
  let entryOff ← match blake3X64Img.entry? "blake3_compress" with
    | some off => pure off
    | none => throw <| IO.userError "blake3X64Img missing blake3_compress entry"
  let imgAsm := emitVerifiedImgAsm blake3X64Img entryOff
  let incArgs ← clangIncludeArgs
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/blake3_x64_test_{stamp}"
  IO.FS.createDirAll dir
  try
    let c0File := dir / "blake3_c0.c"
    let drvFile := dir / "blake3_drv.c"
    let imgAsmFile := dir / "blake3_img.s"
    let ubsanClangExe := dir / "blake3_ubsan_clang"
    let ubsanGccExe := dir / "blake3_ubsan_gcc"
    let benchExe := dir / "blake3_bench_x64"
    IO.FS.writeFile c0File c0Src
    IO.FS.writeFile drvFile ubsanAndBenchDriverC
    IO.FS.writeFile imgAsmFile imgAsm

    -- 2a. Clang C99 UBSan (`-fsanitize=undefined -fsanitize-trap=all`)
    let _ ← runCmdChecked "clang" (incArgs ++ #[
      "-std=c99", "-O2", "-fwrapv", "-fno-strict-aliasing",
      "-fsanitize=undefined", "-fsanitize-trap=all",
      "-Wall", "-Wextra", "-Werror", "-Wno-unused-variable", "-Wno-unused-but-set-variable",
      "-I", "LeanQbe/T/Runtime",
      c0File.toString, drvFile.toString, "-o", ubsanClangExe.toString])
    let ubsanOut ← runCmdChecked ubsanClangExe.toString #[]

    -- 2b. GCC C99 runtime UBSan (`-fsanitize=undefined -fno-sanitize-recover=all`) if available:
    if ← System.FilePath.pathExists "/usr/bin/gcc" then
      let _ ← runCmdChecked "/usr/bin/gcc" #[
        "-std=c99", "-O2", "-fwrapv", "-fno-strict-aliasing",
        "-fsanitize=undefined", "-fno-sanitize-recover=all",
        "-Wall", "-Wextra", "-Werror", "-Wno-unused-variable", "-Wno-unused-but-set-variable",
        "-I", "LeanQbe/T/Runtime",
        c0File.toString, drvFile.toString, "-o", ubsanGccExe.toString]
      let ubsanGccOut ← runCmdChecked ubsanGccExe.toString #[]
      if ubsanGccOut != ubsanOut then
        throw <| IO.userError "GCC UBSan output differed from Clang UBSan output"

    -- 3. Native `blake3X64Img.text` (`byteSem`-verified machine bytes) + `clang -O3` benchmark
    let _ ← runCmdChecked "clang" (incArgs ++ #[
      "-std=c99", "-O3", "-fwrapv", "-fno-strict-aliasing", "-DWITH_NATIVE",
      "-I", "LeanQbe/T/Runtime",
      imgAsmFile.toString, c0File.toString, drvFile.toString, "-o", benchExe.toString])
    let benchOut ← if ← System.FilePath.pathExists "/usr/bin/taskset" then
      runCmdChecked "/usr/bin/taskset" #["-c", "0", benchExe.toString]
    else
      runCmdChecked benchExe.toString #[]

    let lines := benchOut.splitOn "\n"
    let findVal (pfx : String) : IO String := do
      match lines.find? (·.startsWith pfx) with
      | some ln => pure (ln.replace pfx "")
      | none => throw <| IO.userError s!"missing {pfx} in:\n{benchOut}"

    if (← findVal "EMPTY64=") != hexOfList blake3_empty_expected64 then
      throw <| IO.userError "Native/PrintC empty vector mismatch"
    if (← findVal "LEN1_32=") != hexOfList blake3_len1_expected32 then
      throw <| IO.userError "Native/PrintC 1-byte vector mismatch"
    if (← findVal "ABC64=") != hexOfList blake3_abc_expected64 then
      throw <| IO.userError "Native/PrintC abc vector mismatch"
    if (← findVal "LEN64_64=") != hexOfList blake3_len64_expected64 then
      throw <| IO.userError "Native/PrintC 64-byte vector mismatch"
    if (← findVal "LEN65_32=") != hexOfList blake3_len65_expected32 then
      throw <| IO.userError "Native/PrintC 65-byte chained vector mismatch"
    if (← findVal "HI_CTR64=") != hexOfList specHiCtr then
      throw <| IO.userError "Native/PrintC 64-bit counter vector mismatch"

    let imgCyc ← findVal "BENCH_IMG_CYC_BLK="
    let imgCpb ← findVal "BENCH_IMG_CPB="
    let clCyc  ← findVal "BENCH_CLANG_O3_CYC_BLK="
    let clCpb  ← findVal "BENCH_CLANG_O3_CPB="
    IO.println
      (s!"[BLAKE3 x64 byteSem + UBSan + FastInterp OK] img_bytes={blake3X64Img.text.size} " ++
        s!"leanqbe_x64={imgCyc} cyc/blk ({imgCpb} cpb, 224 rorx, 0 branches) vs " ++
        s!"clang -O3={clCyc} cyc/blk ({clCpb} cpb)")
  finally
    IO.FS.removeDirAll dir

end ParityAndBench

end LeanQbeTest.T.Blake3Test
