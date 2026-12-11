/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.BoringSslDispatchDemoCommon
import LeanQbe.T.IL
import LeanQbe.T.Module
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Portable
import LeanQbe.T.Native.CertBridge
import LeanQbe.T.MainLemmas
import LeanQbe.T.MainHints
import LeanQbe.T.MainLink
import LeanQbe.T.MainCertCore
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
import LeanQbe.T.Amd64.AsmV2.CodeImageBridge
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.BoringSslDispatchDemoCommon
meta import LeanQbe.T.Module
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Native.Spec
meta import LeanQbe.T.Amd64.Frame
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Native.ByteSemDecode
meta import LeanQbe.T.Amd64.Native.ByteSemInterp
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL 4-Subsystem End-to-End SysV x86-64 `byteSem` & Live Native Suite (`exp/CO-3`, x64)

Arch-isolated (`0` `Arm64` imports, strict `[M6]` private-import leaf test, `<= std3`) end-to-end
SysV x86-64 compilation, pinned 8-byte `[jmp rel32 f; nop 3]` `.text` trampoline verification,
closed host-free `Amd64.Native.byteSem` `Realization` & `Returns` execution, Intel XED trampoline
decoding, and live native ELF64 `.o` + `cc` execution across all 4 BoringSSL C++0 hierarchies,
importing shared `CoreProof` from `LeanQbeTest.T.BoringSslDispatchDemoCommon`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslDispatchDemoX64Test

open LeanQbeTest.T.BoringSslDispatchDemoCommon

/-! ## 0. Architecture-Isolation Guard (`0` `Arm64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let armMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !armMods.isEmpty then
    throwError "BoringSslDispatchDemoX64Test leaked Arm64 imports: {armMods.toList}"

/-! ## 1. SysV x86-64 `LinkedCertTables`, `compileTables_sound`, & Pinned 8B Trampoline `byteSem` -/

section X64Native
open Kraken
open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.Native
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

open scoped LeanQbe.T in
linked_seg_cert_tables! bsslX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean bsslDemoMod_module
  (hints := live) (chunkSize := 4) (maxBound := 2048)

x64_native_image bsslX64Img := bsslX64Cert.code exports ["bssl_tls_checked_dispatch"]

theorem bsslX64Img_ok : ImageOk bsslX64Img ["bssl_tls_checked_dispatch"] :=
  ImageOk.of_checkValidNat bsslX64Img.valid

theorem bsslX64_abiClean : abiClean bsslX64Cert.code = true := by t_kernel_rfl

theorem bsslX64_noBareRelLabel (base : Int64)
    (hfit : base.toUInt64.toNat + bsslX64Img.text.size < 2 ^ 64) :
    noBareRelLabelProg (bsslX64Img.hostOf base).prog = true := by
  change noBareRelLabelProg (x64V2HostOfCheck bsslX64Img.check base).prog = true
  rw [(checkImage_loaded bsslX64Img.check base hfit).1]
  t_kernel_rfl

theorem bsslX64_strides_ok :
    checkTableStrides .allRel32 bsslX64Cert.code bsslX64Cert.tablesList = true := by
  t_kernel_rfl

/-- Closed (`0` build hypotheses): `x64_tablesOk_of_codeImage` discharges `x64Target.TablesOk`
across all emitted 8-byte `[jmp rel32 f; nop 3]` `.text` trampoline tables at every `base`. -/
theorem bsslX64_tablesOk (base : Int64)
    (hfit : base.toUInt64.toNat + bsslX64Img.text.size < 2 ^ 64) :
    x64Target.TablesOk (bsslX64Img.hostOf base) bsslX64Cert.tablesList :=
  x64_tablesOk_of_codeImage (bsslX64Img.loaded base hfit).2
    (checkImage_loaded bsslX64Img.check base hfit).1
    (checkImage_loaded bsslX64Img.check base hfit).2.1
    bsslX64_strides_ok

local instance : PostPairOkTables x64Target where
  label_mem _ := PostPairOk.label_mem (T := x64Target)
  lowerFn_tables_correct _ := x64_postPair_lowerFn_tables_correct

/-- Direct whole-module `compileTables_sound` verification over `bsslX64Cert.compiled`. -/
theorem bsslX64_compileTables_sound (base : Int64)
    (hfit : base.toUInt64.toNat + bsslX64Img.text.size < 2 ^ 64) :
    ∀ p ∈ bsslX64Cert.bounds, ∃ f ∈ bsslDemoMod_module.fns,
      p.1 = f.name ∧ x64Target.Defined (bsslX64Img.hostOf base) p.1 ∧
      x64Target.FnSpec (bsslX64Img.hostOf base) p.1
        (legalEnv x64LegalTarget (Env.ofModule bsslDemoMod_module bsslDemoUnit.bodyEnv)
          p.1 (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs)) p.2 0 := by
  have hcm : compileModuleTables x64Target.toIsa x64LegalTarget x64Target.frame.raBytes [] [] 0
      bsslX64Cert.tablesList bsslDemoMod_module.fns (chunksHintsTables bsslX64Cert.chunks) =
      .ok (bsslX64Cert.code, bsslX64Cert.bounds) :=
    bsslX64Cert.fns_eq ▸ bsslX64Cert.compiled.compileModuleTables_eq
  obtain ⟨hinf, hload⟩ := bsslX64Img.loaded base hfit
  have hu : x64Target.LabelsUnique (bsslX64Img.hostOf base) :=
    fun i j l hi hj => hload.labels_unique i j l hi hj
  exact compileTables_sound x64Target (bsslX64Img.hostOf base) x64LegalTarget
    bsslDemoMod_module bsslDemoUnit.bodyEnv [] [] 0 bsslX64Cert.tablesList
    (chunksHintsTables bsslX64Cert.chunks) bsslX64Cert.code bsslX64Cert.bounds 0
    hcm hinf hu bsslDemoMod_checkAcyclic (fun f hf => bsslDemoUnit.fn_wf hf)
    bsslX64Cert.supportsAll (fun f hf => bsslDemoUnit.bodyEnv_wp hf)
    (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (fun _ hx => nomatch hx) (bsslX64_tablesOk base hfit)

theorem bsslX64_nativeFnSpec (base : Int64)
    (hfit : base.toUInt64.toNat + bsslX64Img.text.size < 2 ^ 64)
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ bsslDemoUnit.mod.fns) :
    x64Target.FnSpec (bsslX64Img.hostOf base) fn
      (bsslDemoUnit.nativeSpec fn l) (bsslX64Cert.bound fn) 0 := by
  obtain ⟨hinf, hload⟩ := bsslX64Img.loaded base hfit
  have hu : x64Target.LabelsUnique (bsslX64Img.hostOf base) :=
    fun i j l hi hj => hload.labels_unique i j l hi hj
  have hfn := (bsslX64Cert.fnSpec (bsslX64Img.hostOf base) bsslDemoUnit.bodyEnv 0 hinf hu
    bsslDemoMod_checkAcyclic (fun f hf => bsslDemoUnit.fn_wf hf)
    (fun f hf => bsslDemoUnit.bodyEnv_wp hf) (fun _ hx => nomatch hx)
    ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩ (fun _ hx => nomatch hx)
    (bsslX64_tablesOk base hfit) hmem).2
  have hsig : (fn, nativeSig l, [i64]) ∈ bsslDemoUnit.mod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem (f := Fn.sig) hmem)
  refine Target.FnSpec.of_spec x64Target
    (fnSpec_of_legalEnv_legalSig_eq (nativeSig_legalSig (lt := x64LegalTarget) rfl l)
      rfl hsig hfn) ?_
  intro xs m Q X hs
  obtain ⟨_, _, hΓ⟩ := QbeUnit.bodyEnv_of_nativeSpec hs
    (fun g cs ys m' => X g (x64LegalTarget.legalSig cs) (encodeTup x64LegalTarget cs ys) m')
  exact hΓ

noncomputable def bsslX64RealPinned :
    Realization (pinnedSem bsslX64Img.hostOf) bsslDemoUnit :=
  ⟨bsslX64Img, ["bssl_tls_checked_dispatch"], fun {fn _ _ _} hfn hcall => by
    have ⟨_, hmem, _, _, _⟩ := hcall
    exact spec_of_nativeFnSpec bsslX64Img_ok
      (Nat.le_trans (bsslX64Cert.bound_le_max fn) (by decide : 2048 ≤ maxNativeStack))
      hfn hcall fun base hfit =>
        ⟨(bsslX64Img.loaded base hfit).2, bsslX64_nativeFnSpec base hfit hmem⟩⟩

/-- Closed host-free SysV x86-64 `Realization byteSem` of `bsslDemoUnit` (`<= std3`). -/
noncomputable def bsslX64Real : Realization byteSem bsslDemoUnit :=
  let _ := bsslX64_abiClean
  realize_byteSem bsslX64RealPinned bsslX64Img_ok.size_lt bsslX64_noBareRelLabel

theorem bsslX64_spec (mTag aTag dTag : UInt64) :
    bsslX64Img.Spec byteSem (bsslDom mTag aTag dTag) "bssl_tls_checked_dispatch"
      (bsslAbi mTag aTag dTag) (bsslPost mTag aTag dTag) :=
  bsslX64Real.lift List.mem_cons_self (bssl_callSpec mTag aTag dTag)

/-- Closed operational `Amd64.Native.byteSem` `Returns` witness for TLS 1.3 + AES-128-GCM + SHA-256
+ `MemBio` RAII (`0x000a01050070207a#64`). -/
theorem bsslX64_tls13_returns_byteSem :
    ∃ obs, bsslX64Img.Returns byteSem "bssl_tls_checked_dispatch" (bsslAbi 0 0 0) #[] obs ∧
      (bsslProc 0 0 0).Returns #[] obs ∧ obs.rc = 0x000a01050070207a#64 :=
  bsslX64Real.exists_returns (P := bsslProc 0 0 0) List.mem_cons_self (bsslDom_empty 0 0 0)

/-- Closed operational `Amd64.Native.byteSem` `Returns` witness for DTLS 1.3 + ChaCha20-Poly1305 +
SHA-384 + `CountingSinkBio` RAII (`0x01140206007a6954#64`). -/
theorem bsslX64_dtls13_returns_byteSem :
    ∃ obs, bsslX64Img.Returns byteSem "bssl_tls_checked_dispatch" (bsslAbi 1 1 1) #[] obs ∧
      (bsslProc 1 1 1).Returns #[] obs ∧ obs.rc = 0x01140206007a6954#64 :=
  bsslX64Real.exists_returns (P := bsslProc 1 1 1) List.mem_cons_self (bsslDom_empty 1 1 1)

/-- Closed operational `Amd64.Native.byteSem` `Returns` witness for C-ABI boundary rejection
(`method_tag = 2 -> 0#64`). -/
theorem bsslX64_reject_returns_byteSem :
    ∃ obs, bsslX64Img.Returns byteSem "bssl_tls_checked_dispatch" (bsslAbi 2 0 0) #[] obs ∧
      (bsslProc 2 0 0).Returns #[] obs ∧ obs.rc = 0#64 :=
  bsslX64Real.exists_returns (P := bsslProc 2 0 0) List.mem_cons_self (bsslDom_empty 2 0 0)

theorem bsslX64_consistent (mTag aTag dTag : UInt64) :
    ¬ QbeCallSpec bsslDemoUnit "bssl_tls_checked_dispatch"
        (bsslAbi mTag aTag dTag) (bsslDom mTag aTag dTag) (fun _ _ => False) :=
  bsslX64Real.consistent (P := bsslProc mTag aTag dTag) List.mem_cons_self
    (bsslDom_empty mTag aTag dTag)

/-- Intel XED decoding (`decodeXed?` → `decodeToKraken`) on a concrete 8-byte `.text` trampoline
slot (`[0xE9 rel32 (5B); 0x0F 0x1F 0x00 (3B)]`), plus `>= 10` emitted `CallTable`s in
`bsslX64Cert.tablesList`. -/
theorem bsslX64_trampoline_xed_decode :
    let sampleSlot : ByteArray := ⟨#[0xe9, 0xd0, 0xfb, 0xff, 0xff, 0x0f, 0x1f, 0x00]⟩
    let sampleNop : ByteArray := ⟨#[0x0f, 0x1f, 0x00]⟩
    decide (10 ≤ bsslX64Cert.tablesList.length) = true ∧
    (((decodeXed? sampleSlot).bind decodeToKraken).map (·.len),
     ((decodeXed? sampleNop).bind decodeToKraken).map (·.len)) = (some 5, some 3) := by
  dsimp only
  exact ⟨by t_kernel_rfl, by t_kernel_rfl⟩

/-! ## 2. Live Native SysV x86-64 ELF64 `.o` Emission, `cc` Link, & Native Execution -/

#eval show Lean.MetaM Unit from do
  let fns := bsslDemoMod_module.fns
  let globals := fns.map Fn.name
  let hints := fns.map (Fn.computeHintsTables x64Isa x64LegalTarget)
  let tables := (fns.flatMap (fun f => (f.midTables x64LegalTarget).tables)).eraseDups
  let (liveCode, _) ← match compileModuleTables x64Isa x64LegalTarget x64Frame.raBytes
      [] [] 0 tables fns hints with
    | .ok cb => pure cb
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
    let b := lm.bytes
    let sz := b.size
    if sz < 16 || b[sz - 8]! != 0xe9 || b[sz - 3]! != 0x0f ||
       b[sz - 2]! != 0x1f || b[sz - 1]! != 0x00 then
      throwError "expected pinned 8B [0xE9 rel32; 0x0F 0x1F 0x00] trailing trampoline slot"
  let elfObj ← match emitElf64 lmAlign (some ["bssl_tls_checked_dispatch"]) with
    | .ok bs => pure bs
    | .error e => throwError "emitElf64 failed: {e}"
  let driverC := "
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uint64_t bssl_tls_checked_dispatch(uint8_t *arena, uint64_t m, uint64_t a, uint64_t d);
int main(void) {
  static const uint64_t cases[5][4] = {
    {0, 0, 0, 0x000a01050070207aULL},
    {1, 1, 1, 0x01140206007a6954ULL},
    {0, 1, 1, 0x010a010500706954ULL},
    {1, 0, 0, 0x00140206007a207aULL},
    {2, 0, 0, 0ULL}
  };
  for (int i = 0; i < 5; ++i) {
    uint8_t arena[336];
    memset(arena, 0, sizeof(arena));
    uint64_t r = bssl_tls_checked_dispatch(arena, cases[i][0], cases[i][1], cases[i][2]);
    if (r != cases[i][3]) {
      fprintf(stderr, \"native x64 mismatch[%d]: got 0x%llx want 0x%llx\\n\",
        i, (unsigned long long)r, (unsigned long long)cases[i][3]);
      return 1;
    }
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
            cPath.toString, objPath.toString, "-o", binPath.toString]
        }
        if comp.exitCode == 0 then linked := true
    if !linked then
      let comp ← IO.Process.output {
        cmd := "cc"
        args := #[cPath.toString, objPath.toString, "-o", binPath.toString]
      }
      throwError "native x64 cc link failed:\n{comp.stderr}"
    let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
    if runOut.exitCode != 0 then
      throwError "native x64 binary execution failed (rc={runOut.exitCode}):\n{runOut.stderr}"

end X64Native

/-! ## 3. Strict `<= std3` Axiom Audit & Public Headline Witness -/

public theorem co3_boringssl_x64_suite_std3 : True := by
  have _ := @bsslX64Img_ok
  have _ := @bsslX64_abiClean
  have _ := @bsslX64_noBareRelLabel
  have _ := @bsslX64_strides_ok
  have _ := @bsslX64_tablesOk
  have _ := @bsslX64_compileTables_sound
  have _ := @bsslX64_nativeFnSpec
  have _ := @bsslX64Real
  have _ := @bsslX64_spec
  have _ := @bsslX64_tls13_returns_byteSem
  have _ := @bsslX64_dtls13_returns_byteSem
  have _ := @bsslX64_reject_returns_byteSem
  have _ := @bsslX64_consistent
  have _ := @bsslX64_trampoline_xed_decode
  exact trivial

#assert_std3 bsslDemoMod_ok
#assert_std3 bssl_callSpec
#assert_std3 bsslX64Img_ok
#assert_std3 bsslX64_abiClean
#assert_std3 bsslX64_noBareRelLabel
#assert_std3 bsslX64_strides_ok
#assert_std3 bsslX64_tablesOk
#assert_std3 bsslX64_compileTables_sound
#assert_std3 bsslX64_nativeFnSpec
#assert_std3 bsslX64Real
#assert_std3 bsslX64_spec
#assert_std3 bsslX64_tls13_returns_byteSem
#assert_std3 bsslX64_dtls13_returns_byteSem
#assert_std3 bsslX64_reject_returns_byteSem
#assert_std3 bsslX64_consistent
#assert_std3 bsslX64_trampoline_xed_decode
#assert_std3 co3_boringssl_x64_suite_std3

end LeanQbeTest.T.BoringSslDispatchDemoX64Test
