module

import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Crypto.Blake3.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.MainCertInline
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Crypto.Blake3.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed AArch64 `byteSem` Realization, CT Audit & Static Census for `blake3_compress`

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`:
1. `blake3Arm64Cert` & `blake3Arm64Img`: verified AArch64 compiler certificate and `Nat`-literal
   machine image (`arm64_image_check`) decoded against the `158` official Arm XML rows.
2. `blake3Arm64Real : Realization Arm64.Native.byteSem blake3Unit`: closed host-free AArch64
   `byteSem` realization + `blake3_arm64_spec`, `blake3_arm64_consistent`,
   `blake3_arm64_exists_returns`, and official BLAKE3 vector `byteSem` theorems.
3. Kernel-checked AArch64 machine-code straight-line constant-time & rotation audit
   (`0` conditional branches, `0` indirect jumps/calls, `0` `UDIV`/`SDIV`, `224` `EXTR`/`ROR`
   32-bit rotates).
4. `#assert_std3` across all AArch64 realization & vector theorems.
5. Static instruction census vs `clang -O3 --target=aarch64-linux-gnu -mcpu=neoverse-v2`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Blake3Arm64Test

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Blake3 LeanQbe.T.Examples.Crypto.Blake3.Spec
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

/-! ## 1. Closed AArch64 `Realization byteSem blake3Unit` -/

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
linked_seg_cert! blake3Arm64Cert
  armTarget armLayout armLegalTarget armLabelClean blake3FlatMod
  (hints := live) (chunkSize := 1) (compile := false)

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check blake3Arm64Img := blake3Arm64Cert.code
  exports ["blake3_compress"]

theorem blake3_arm64_abiClean : abiClean blake3Arm64Cert.code = true := by
  t_kernel_rfl

theorem blake3_arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + blake3Arm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf blake3Arm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def blake3Arm64RealRaw : Realization byteSem blake3FlatUnit :=
  realizeLinked blake3FlatUnit blake3Arm64Cert (by decide)
    blake3Arm64Img.image ["blake3_compress"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat blake3Arm64Img.core))
    (imageHostOf blake3Arm64Img.core) blake3Arm64Img.hosts
    blake3_arm64_abiClean blake3_arm64_noLitAddr

theorem blake3Arm64Real_lift :
    ∀ {fn abi dom post}, fn ∈ (["blake3_compress"] : List Sym) →
      QbeCallSpec blake3Unit fn abi dom post →
        blake3Arm64Img.image.Spec byteSem dom fn abi post :=
  fun hmem hspec => blake3Arm64RealRaw.lift hmem (blake3Flat_of_callSpec hspec)

/-- Closed host-free AArch64 `byteSem` realization of `blake3Unit` (`<= std3`). -/
@[native_realization] noncomputable def blake3Arm64Real :
    Realization byteSem blake3Unit :=
  Realization.mk blake3Arm64Img.image ["blake3_compress"] blake3Arm64Real_lift

/-- Closed host-free AArch64 `CodeImage.Spec` (`byteSem`) for `blake3_compress`. -/
theorem blake3_arm64_spec :
    blake3Arm64Img.image.Spec byteSem blake3Dom "blake3_compress" blake3Abi blake3Post :=
  blake3_realization_spec blake3Arm64Real List.mem_cons_self

theorem blake3_arm64_consistent {cvB blkB mtB : List UInt8}
    (hcv : cvB.length = 32) (hblk : blkB.length = 64) (hmt : mtB.length = 16) :
    ¬ QbeCallSpec blake3Unit "blake3_compress" blake3Abi blake3Dom (fun _ _ => False) :=
  blake3_realization_consistent blake3Arm64Real List.mem_cons_self hcv hblk hmt

theorem blake3_arm64_exists_returns {cvB blkB mtB : List UInt8}
    (hcv : cvB.length = 32) (hblk : blkB.length = 64) (hmt : mtB.length = 16) :
    ∃ obs, blake3Arm64Img.image.Returns byteSem "blake3_compress" blake3Abi
        #[cvB, blkB, mtB] obs ∧
      blake3Proc.Returns #[cvB, blkB, mtB] obs ∧
      obs.rc = 0#64 ∧ obs.outs.size = 1 ∧
      obs.outs[0]! = compressBytes cvB blkB mtB :=
  blake3_realization_exists_returns blake3Arm64Real List.mem_cons_self hcv hblk hmt

theorem blake3_arm64_empty_vector :
    ∃ obs, blake3Arm64Img.image.Returns byteSem "blake3_compress" blake3Abi
        (singleBlockInputs []) obs ∧
      obs.rc = 0#64 ∧ obs.outs[0]! = blake3_empty_expected64 :=
  blake3_realization_empty_vector blake3Arm64Real List.mem_cons_self

theorem blake3_arm64_abc_vector :
    ∃ obs, blake3Arm64Img.image.Returns byteSem "blake3_compress" blake3Abi
        (singleBlockInputs abcBytes) obs ∧
      obs.rc = 0#64 ∧ obs.outs[0]! = blake3_abc_expected64 :=
  blake3_realization_abc_vector blake3Arm64Real List.mem_cons_self

theorem blake3_arm64_len64_vector :
    ∃ obs, blake3Arm64Img.image.Returns byteSem "blake3_compress" blake3Abi
        (singleBlockInputs blockSeq64) obs ∧
      obs.rc = 0#64 ∧ obs.outs[0]! = blake3_len64_expected64 :=
  blake3_realization_len64_vector blake3Arm64Real List.mem_cons_self

theorem blake3_arm64_len65_chained :
    let cv0 := wordsToLEBytes ivCV.toList
    let mt0 := wordsToLEBytes (Meta.ofU64 0#64 64#32 CHUNK_START).toList
    let mt1 := wordsToLEBytes (Meta.ofU64 0#64 1#32 (CHUNK_END ||| ROOT)).toList
    ∃ obs0 obs1,
      blake3Arm64Img.image.Returns byteSem "blake3_compress" blake3Abi
        #[cv0, blockSeq64, mt0] obs0 ∧
      blake3Arm64Img.image.Returns byteSem "blake3_compress" blake3Abi
        #[(obs0.outs[0]!).take 32, padBlock [64], mt1] obs1 ∧
      obs0.rc = 0#64 ∧ obs1.rc = 0#64 ∧
      (obs1.outs[0]!).take 32 = blake3_len65_expected32 :=
  blake3_realization_len65_chained blake3Arm64Real List.mem_cons_self

/-! ## 2. Kernel-Checked AArch64 Machine-Code Straight-Line CT & `EXTR` (`ROR`) Audit -/

/-- Rejects all conditional branches, indirect jumps/calls, calls, and variable-latency divides. -/
def arm64OpCtStraight {w : RegWidth} : Operation w → Bool
  | .B_cond .. | .CBZ .. | .CBNZ .. | .TBZ .. | .TBNZ ..
  | .BR .. | .BLR .. | .BL .. | .SDIV .. | .UDIV .. => false
  | op => opClean op

def arm64DirCtStraight : Arm64Dir → Bool
  | .instr i => arm64OpCtStraight i.operation
  | .label _ => true
  | .byteArray _ | .word _ _ | .align _ _ | .nop _ | .nops _ => false

def arm64ProgCtStraight : List Arm64Dir → Bool
  | [] => true
  | d :: ds => arm64DirCtStraight d && arm64ProgCtStraight ds

def countArm64Extr : List Arm64Dir → Nat
  | [] => 0
  | .instr ⟨_, .EXTR ..⟩ :: ds => 1 + countArm64Extr ds
  | _ :: ds => countArm64Extr ds

/-- Compiled AArch64 `blake3_compress` has `0` conditional branches, `0` indirect branches,
`0` calls, and `0` division instructions (`<= std3`). -/
theorem blake3_arm64_ctStraight : arm64ProgCtStraight blake3Arm64Cert.code = true := by
  t_kernel_rfl

/-- Compiled AArch64 `blake3_compress` emits `224` (`7 * 8 * 4`) single-instruction `EXTR` (`ROR`)
32-bit right rotations (`<= std3`). -/
theorem blake3_arm64_extr_224 : countArm64Extr blake3Arm64Cert.code = 224 := by
  t_kernel_rfl

/-! ## 3. Strict `<= std3` Axiom Assertions -/

#assert_std3 blake3Arm64Real
#assert_std3 blake3_arm64_spec
#assert_std3 blake3_arm64_abiClean
#assert_std3 blake3_arm64_noLitAddr
#assert_std3 blake3_arm64_consistent
#assert_std3 blake3_arm64_exists_returns
#assert_std3 blake3_arm64_empty_vector
#assert_std3 blake3_arm64_abc_vector
#assert_std3 blake3_arm64_len64_vector
#assert_std3 blake3_arm64_len65_chained
#assert_std3 blake3_arm64_ctStraight
#assert_std3 blake3_arm64_extr_224

/-! ## 4. AArch64 Static Instruction Census vs `clang -O3 -mcpu=neoverse-v2` -/

section Arm64Census

private meta def portableBlake3C : String :=
  "typedef __UINT8_TYPE__ uint8_t;\n" ++
  "typedef __UINT32_TYPE__ uint32_t;\n" ++
  "typedef __UINT64_TYPE__ uint64_t;\n" ++
  "typedef __SIZE_TYPE__ size_t;\n" ++
  "static inline uint32_t rotr32(uint32_t x, uint32_t n) {\n" ++
  "  return (x >> n) | (x << (32U - n));\n" ++
  "}\n" ++
  "static inline void g(uint32_t *s, size_t a, size_t b, size_t c, size_t d,\n" ++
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
  "uint64_t ref_blake3_compress(uint32_t * restrict out, const uint32_t * restrict cv,\n" ++
  "                             const uint32_t * restrict block,\n" ++
  "                             const uint32_t * restrict meta) {\n" ++
  "  uint32_t s[16] = {\n" ++
  "    cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],\n" ++
  "    0x6A09E667U, 0xBB67AE85U, 0x3C6EF372U, 0xA54FF53AU,\n" ++
  "    meta[0], meta[1], meta[2], meta[3]\n" ++
  "  };\n" ++
  "  #pragma clang loop unroll(full)\n" ++
  "  for (int r = 0; r < 7; ++r) {\n" ++
  "    const uint8_t *p = PERM[r];\n" ++
  "    g(s,0,4,8,12, block[p[0]], block[p[1]]);\n" ++
  "    g(s,1,5,9,13, block[p[2]], block[p[3]]);\n" ++
  "    g(s,2,6,10,14,block[p[4]], block[p[5]]);\n" ++
  "    g(s,3,7,11,15,block[p[6]], block[p[7]]);\n" ++
  "    g(s,0,5,10,15,block[p[8]], block[p[9]]);\n" ++
  "    g(s,1,6,11,12,block[p[10]],block[p[11]]);\n" ++
  "    g(s,2,7,8,13, block[p[12]],block[p[13]]);\n" ++
  "    g(s,3,4,9,14, block[p[14]],block[p[15]]);\n" ++
  "  }\n" ++
  "  for (int i = 0; i < 8; ++i) {\n" ++
  "    out[i]     = s[i] ^ s[i + 8];\n" ++
  "    out[i + 8] = s[i + 8] ^ cv[i];\n" ++
  "  }\n" ++
  "  return 0;\n" ++
  "}\n"

private meta def isArmLoad {w : RegWidth} : Operation w → Bool
  | .LDR .. | .LDUR .. | .LDP .. | .LDRB .. | .LDRH .. | .LDRSW ..
  | .LDURB .. | .LDURH .. | .LDURSW .. | .LDRSB .. | .LDRSH ..
  | .LDURSB .. | .LDURSH .. | .LDPSW .. => true
  | _ => false

private meta def isArmStore {w : RegWidth} : Operation w → Bool
  | .STR .. | .STUR .. | .STP .. | .STRB .. | .STRH .. | .STURB .. | .STURH .. => true
  | _ => false

#eval show IO Unit from do
  let textBytes := blake3Arm64Img.image.text.size
  let code ← match Driver.compileFns armIsa armLegalTarget blake3Module.fns with
    | .ok c => pure c
    | .error e => throw <| IO.userError s!"arm64 compile failed: {e}"
  let mut totalInsns := 0
  let mut extrInsns := 0
  let mut loadInsns := 0
  let mut storeInsns := 0
  for d in code do
    match d with
    | .instr i =>
      totalInsns := totalInsns + 1
      match i.operation with
      | .EXTR .. => extrInsns := extrInsns + 1
      | op =>
        if isArmLoad op then loadInsns := loadInsns + 1
        else if isArmStore op then storeInsns := storeInsns + 1
    | _ => pure ()
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/blake3_arm64_census_{stamp}"
  IO.FS.createDirAll dir
  try
    let cFile := dir / "ref_blake3.c"
    let sFile := dir / "ref_blake3.s"
    IO.FS.writeFile cFile portableBlake3C
    let res ← IO.Process.output {
      cmd := "clang"
      args := #["-O3", "--target=aarch64-linux-gnu", "-mcpu=neoverse-v2", "-S",
                cFile.toString, "-o", sFile.toString]
    }
    if res.exitCode != 0 then
      throw <| IO.userError s!"clang aarch64 -S failed: {res.stderr}"
    let asmTxt ← IO.FS.readFile sFile
    let mut clangInsns := 0
    let mut clangRor := 0
    for rawLn in asmTxt.splitOn "\n" do
      let ln := rawLn.trimAscii.toString
      if !ln.isEmpty && !ln.startsWith "." && !ln.startsWith "//" && !ln.endsWith ":" then
        clangInsns := clangInsns + 1
        if ln.startsWith "ror\t" || ln.startsWith "ror " ||
           ln.startsWith "extr\t" || ln.startsWith "extr " then
          clangRor := clangRor + 1
    if totalInsns == 0 || textBytes != totalInsns * 4 then
      throw <| IO.userError
        s!"unexpected AArch64 image size: bytes={textBytes}, insns={totalInsns}"
    IO.println (s!"[BLAKE3 Arm64 byteSem OK] leanqbe_arm64: {totalInsns} insns ({textBytes} B, " ++
      s!"{extrInsns} EXTR/ROR, {loadInsns} loads, {storeInsns} stores, 0 cond-branches) vs " ++
      s!"clang -O3 -mcpu=neoverse-v2: {clangInsns} insns ({clangRor} ROR/EXTR)")
  finally
    IO.FS.removeDirAll dir

end Arm64Census

end LeanQbeTest.T.Blake3Arm64Test
