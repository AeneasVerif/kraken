/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.BoringSslDispatchDemoDualCommon
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.AsmV2.CodeImageBridge
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.BoringSslDispatchDemoDualCommon
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Native.ByteSemDecode
meta import LeanQbe.T.Amd64.Native.ByteSemInterp
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# BoringSSL 4-Subsystem End-to-End SysV x86-64 `byteSem` & Live Native Suite
(`BoringSslDispatchDemoX64Test`)

Strictly x86-64 arch-isolated leaf test (`0` `Arm64` imports, `0` `public import`, `<= std3`)
instantiating `BoringSslDispatchDemoDualCommon` onto `Amd64.Native.byteSem`, Intel XED 8B
trampoline decoding, and live ELF64 `.o` + `cc` execution across all 4 BoringSSL C++0 hierarchies.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslDispatchDemoX64Test

open Kraken LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbeTest.T.BoringSslDispatchDemoCommon
open LeanQbeTest.T.BoringSslDispatchDemoDualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "BoringSslDispatchDemoX64Test"
end

/-! ## 1. SysV x86-64 `LinkedCertTables`, Pinned 8B Trampolines, & `byteSem` `Realization` -/

open scoped LeanQbe.T in
linked_seg_cert_tables! bsslX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean bsslDemoMod_module
  (hints := live) (chunkSize := 4) (maxBound := 2048)

x64_native_image bsslX64Img := bsslX64Cert.code exports ["bssl_tls_checked_dispatch"]

private theorem bsslX64Img_ok : ImageOk bsslX64Img bsslExports :=
  ImageOk.of_checkValidNat bsslX64Img.valid

private theorem bsslX64_abiClean : abiClean bsslX64Cert.code = true := by t_kernel_rfl

private theorem bsslX64_noBareRelLabel (base : Int64)
    (hfit : base.toUInt64.toNat + bsslX64Img.text.size < 2 ^ 64) :
    noBareRelLabelProg (bsslX64Img.hostOf base).prog = true := by
  change noBareRelLabelProg (x64V2HostOfCheck bsslX64Img.check base).prog = true
  rw [(checkImage_loaded bsslX64Img.check base hfit).1]
  t_kernel_rfl

private theorem bsslX64_strides_ok :
    checkTableStrides .allRel32 bsslX64Cert.code bsslX64Cert.tablesList = true := by
  t_kernel_rfl

private theorem bsslX64_tablesOk (base : Int64)
    (hfit : base.toUInt64.toNat + bsslX64Img.text.size < 2 ^ 64) :
    x64Target.TablesOk (bsslX64Img.hostOf base) bsslX64Cert.tablesList :=
  x64_tablesOk_of_codeImage (bsslX64Img.loaded base hfit).2
    (checkImage_loaded bsslX64Img.check base hfit).1
    (checkImage_loaded bsslX64Img.check base hfit).2.1 bsslX64_strides_ok

local instance : PostPairOkTables x64Target where
  label_mem _ := PostPairOk.label_mem (T := x64Target)
  lowerFn_tables_correct _ := x64_postPair_lowerFn_tables_correct

private theorem bsslX64_compileTables_sound (base : Int64)
    (hfit : base.toUInt64.toNat + bsslX64Img.text.size < 2 ^ 64) :
    ∀ p ∈ bsslX64Cert.bounds, ∃ f ∈ bsslDemoMod_module.fns,
      p.1 = f.name ∧ x64Target.Defined (bsslX64Img.hostOf base) p.1 ∧
      x64Target.FnSpec (bsslX64Img.hostOf base) p.1
        (legalEnv x64LegalTarget (Env.ofModule bsslDemoMod_module bsslDemoUnit.bodyEnv)
          p.1 (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs)) p.2 0 := by
  obtain ⟨hinf, hload⟩ := bsslX64Img.loaded base hfit
  exact bssl_compileTables_sound_of bsslX64Cert (bsslX64Img.hostOf base) hinf
    (fun i j l hi hj => hload.labels_unique i j l hi hj) (bsslX64_tablesOk base hfit)

private theorem bsslX64_nativeFnSpec (base : Int64)
    (hfit : base.toUInt64.toNat + bsslX64Img.text.size < 2 ^ 64)
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ bsslDemoUnit.mod.fns) :
    x64Target.FnSpec (bsslX64Img.hostOf base) fn
      (bsslDemoUnit.nativeSpec fn l) (bsslX64Cert.bound fn) 0 := by
  obtain ⟨hinf, hload⟩ := bsslX64Img.loaded base hfit
  exact bssl_nativeFnSpec_of rfl bsslX64Cert (bsslX64Img.hostOf base) hinf
    (fun i j l hi hj => hload.labels_unique i j l hi hj) (bsslX64_tablesOk base hfit) hmem

private noncomputable def bsslX64RealPinned :
    Realization (pinnedSem bsslX64Img.hostOf) bsslDemoUnit :=
  ⟨bsslX64Img, bsslExports, fun {fn _ _ _} hfn hcall => by
    have ⟨_, hmem, _, _, _⟩ := hcall
    exact spec_of_nativeFnSpec bsslX64Img_ok (bssl_bound_le_max bsslX64Cert fn) hfn hcall
      fun base hfit => ⟨(bsslX64Img.loaded base hfit).2, bsslX64_nativeFnSpec base hfit hmem⟩⟩

private noncomputable def bsslX64Real : Realization byteSem bsslDemoUnit :=
  let _ := bsslX64_abiClean
  realize_byteSem bsslX64RealPinned bsslX64Img_ok.size_lt bsslX64_noBareRelLabel

private theorem bsslX64_spec (mTag aTag dTag : UInt64) :
    bsslX64Img.Spec byteSem (bsslDom mTag aTag dTag) "bssl_tls_checked_dispatch"
      (bsslAbi mTag aTag dTag) (bsslPost mTag aTag dTag) :=
  bssl_spec_of bsslX64Real List.mem_cons_self mTag aTag dTag

private theorem bsslX64_tls13_returns_byteSem :
    ∃ obs, bsslX64Img.Returns byteSem "bssl_tls_checked_dispatch" (bsslAbi 0 0 0) #[] obs ∧
      (bsslProc 0 0 0).Returns #[] obs ∧ obs.rc = 0x000a01050070207a#64 :=
  bssl_tls13_returns_of bsslX64Real List.mem_cons_self

private theorem bsslX64_dtls13_returns_byteSem :
    ∃ obs, bsslX64Img.Returns byteSem "bssl_tls_checked_dispatch" (bsslAbi 1 1 1) #[] obs ∧
      (bsslProc 1 1 1).Returns #[] obs ∧ obs.rc = 0x01140206007a6954#64 :=
  bssl_dtls13_returns_of bsslX64Real List.mem_cons_self

private theorem bsslX64_reject_returns_byteSem :
    ∃ obs, bsslX64Img.Returns byteSem "bssl_tls_checked_dispatch" (bsslAbi 2 0 0) #[] obs ∧
      (bsslProc 2 0 0).Returns #[] obs ∧ obs.rc = 0#64 :=
  bssl_reject_returns_of bsslX64Real List.mem_cons_self

private theorem bsslX64_consistent (mTag aTag dTag : UInt64) :
    ¬ QbeCallSpec bsslDemoUnit "bssl_tls_checked_dispatch"
        (bsslAbi mTag aTag dTag) (bsslDom mTag aTag dTag) (fun _ _ => False) :=
  bssl_consistent_of bsslX64Real List.mem_cons_self mTag aTag dTag

private theorem bsslX64_trampoline_xed_decode :
    let sampleSlot : ByteArray := ⟨#[0xe9, 0xd0, 0xfb, 0xff, 0xff, 0x0f, 0x1f, 0x00]⟩
    let sampleNop : ByteArray := ⟨#[0x0f, 0x1f, 0x00]⟩
    decide (10 ≤ bsslX64Cert.tablesList.length) = true ∧
    (((decodeXed? sampleSlot).bind decodeToKraken).map (·.len),
     ((decodeXed? sampleNop).bind decodeToKraken).map (·.len)) = (some 5, some 3) :=
  ⟨by t_kernel_rfl, by t_kernel_rfl⟩

/-! ## 2. Live Native SysV x86-64 ELF64 `.o` Emission, `cc` Link, & Native Execution -/

#eval show Lean.MetaM Unit from do
  let (globals, liveCode) ← match evalBsslLiveCode x64Isa x64LegalTarget with
    | .ok p => pure p
    | .error e => throwError "compileModuleTables failed: {e}"
  let imgSz := bsslX64Img.text.size
  let xedJmp := ((decodeXed? (bsslX64Img.text.extract (imgSz - 8) imgSz)).bind decodeToKraken).map
    (·.len)
  let xedNop := ((decodeXed? (bsslX64Img.text.extract (imgSz - 3) imgSz)).bind decodeToKraken).map
    (·.len)
  if xedJmp != some 5 || xedNop != some 3 then
    throwError "XED decode mismatch on bsslX64Img trailing trampoline: ({xedJmp}, {xedNop})"
  let lmNoAlign ← match lowerDirectives globals liveCode false true with
    | .ok m => pure m
    | .error e => throwError "ElfLower (loopAlign=false) failed: {e}"
  let lmAlign ← match lowerDirectives globals liveCode true true with
    | .ok m => pure m
    | .error e => throwError "ElfLower (loopAlign=true) failed: {e}"
  if !lmNoAlign.relocs.isEmpty || !lmAlign.relocs.isEmpty then
    throwError "expected 0 ELF relocs on closed bsslX64Cert.code"
  for lm in [lmNoAlign, lmAlign] do
    let b := lm.bytes; let sz := b.size
    if sz < 16 || b[sz - 8]! != 0xe9 || b[sz - 3]! != 0x0f ||
       b[sz - 2]! != 0x1f || b[sz - 1]! != 0x00 then
      throwError "expected pinned 8B [0xE9 rel32; 0x0F 0x1F 0x00] trailing trampoline slot"
  let elfObj ← match emitElf64 lmAlign (some bsslExports) with
    | .ok bs => pure bs
    | .error e => throwError "emitElf64 failed: {e}"
  let driverC := "
#include <stdint.h>
#include <string.h>
extern uint64_t bssl_tls_checked_dispatch(uint8_t *arena, uint64_t m, uint64_t a, uint64_t d);
int main(void) {
  static const uint64_t cases[5][4] = {
    {0, 0, 0, 0x000a01050070207aULL}, {1, 1, 1, 0x01140206007a6954ULL},
    {0, 1, 1, 0x010a010500706954ULL}, {1, 0, 0, 0x00140206007a207aULL}, {2, 0, 0, 0ULL}
  };
  for (int i = 0; i < 5; ++i) {
    uint8_t arena[336];
    memset(arena, 0, sizeof(arena));
    if (bssl_tls_checked_dispatch(arena, cases[i][0], cases[i][1], cases[i][2]) != cases[i][3])
      return i + 1;
  }
  return 0;
}
"
  IO.FS.withTempDir fun dir => do
    let objPath := dir / "bssl_x64.o"
    let cPath := dir / "bssl_x64_main.c"
    let binPath := dir / "bssl_x64.bin"
    IO.FS.writeBinFile objPath elfObj
    IO.FS.writeFile cPath driverC
    let mut linked := false
    for cc in ["clang", "gcc", "cc"] do
      if !linked then
        let comp ← IO.Process.output {
          cmd := cc
          args := #["-std=c99", "-O2", "-Wall", "-Werror",
            cPath.toString, objPath.toString, "-o", binPath.toString] }
        if comp.exitCode == 0 then linked := true
    if !linked then
      throwError "native x64 cc link failed"
    let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
    if runOut.exitCode != 0 then
      throwError "native x64 binary execution failed (rc={runOut.exitCode}):\n{runOut.stderr}"

/-! ## 3. Strict `<= std3` Axiom Audit -/

private theorem co3_boringssl_x64_suite_std3 : True :=
  let _ := @bsslX64_compileTables_sound
  let _ := @bsslX64_spec
  let _ := @bsslX64_tls13_returns_byteSem
  let _ := @bsslX64_dtls13_returns_byteSem
  let _ := @bsslX64_reject_returns_byteSem
  let _ := @bsslX64_consistent
  let _ := @bsslX64_trampoline_xed_decode
  trivial

#assert_std3 co3_boringssl_x64_suite_std3

end LeanQbeTest.T.BoringSslDispatchDemoX64Test
