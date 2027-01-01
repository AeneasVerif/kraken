/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Ic5StackArgsDualCommon
import LeanQbe.T.Amd64.Native.ByteSemStack
import LeanQbe.T.Amd64.Native.RealizeRo
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainCertMeta
meta import LeanQbeTest.T.Ic5StackArgsDualCommon
meta import LeanQbe.T.Main
meta import LeanQbe.T.Rodata
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.Native.ByteSemRo
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arch-Isolated x86-64 BoringSSL Stack-Args & CallTable End-to-End Test (`Ic5StackArgsX64Test`)

Strictly x86-64 arch-isolated leaf test (`0` Arm64/`Kraken.AArch64` imports, `0` `public import`,
`<= std3`) instantiating `Ic5StackArgsDualCommon` onto `Amd64.Native.byteSemStack` plus live ELF64
`.o` emission, `readelf`, and C99 `-fsanitize=undefined,address` execution across 13, 10, & 7 args.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Ic5StackArgsX64

open Kraken.X64
open LeanQbe.T LeanQbe.T.Native
open LeanQbeTest.T.Ic5StackArgs LeanQbeTest.T.Ic5StackArgsDualCommon

/-! ## 0. Architecture-Isolation Guard (`0` `Arm64` / `Kraken.AArch64` Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "Ic5StackArgsX64Test"
end

/-! ## 1. Compilation, `LinkedCertTablesStack`, & `Ic5EntryLift` (`<= std3`) -/

private abbrev ic5X64Hints : List Amd64.x64Target.toIsa.Hints :=
  by_elab
    let hs : List (Hints Reg64 RegMm CondCode) :=
      ic5Module.fns.map (buildLinearStackHints Amd64.x64Target.toIsa)
    return Lean.toExpr hs

private def ic5X64CompileRes : Except String (List Kraken.X64.Directive × List (Sym × Nat)) :=
  compileModuleTablesStack Amd64.x64Target.toIsa Amd64.x64LegalTarget
    Amd64.x64Target.frame.raBytes [] [] 0 ic5Tables ic5Module.fns ic5X64Hints

private def ic5X64AllCheckFn
    (res : Except String (List Kraken.X64.Directive × List (Sym × Nat))) : Bool :=
  match res with
  | .error _ => false
  | .ok (code, bounds) =>
    checkCompileTablesResultWithLabels Amd64.x64Target.frame.label
      Amd64.x64Layout.labelsNodup Amd64.x64Layout.progSmall
      (.ok (code, bounds)) ic5FnNames ic5TableNames [] 2048 &&
    Amd64.Native.noBareRelLabelProg code

private theorem ic5X64AllCheck_parts
    {res : Except String (List Kraken.X64.Directive × List (Sym × Nat))}
    (h : ic5X64AllCheckFn res = true) :
    checkCompileTablesResultWithLabels Amd64.x64Target.frame.label
      Amd64.x64Layout.labelsNodup Amd64.x64Layout.progSmall
      res ic5FnNames ic5TableNames [] 2048 = true ∧
    Amd64.Native.noBareRelLabelProg (extractCode res) = true := by
  cases res with
  | error _ => cases h
  | ok cb =>
    rcases cb with ⟨_, _⟩
    simp only [ic5X64AllCheckFn, extractCode] at h ⊢
    exact (Bool.and_eq_true _ _).mp h

private theorem ic5X64AllCheck_ok : ic5X64AllCheckFn ic5X64CompileRes = true := by
  t_kernel_rfl

private noncomputable def ic5X64Cert :
    LinkedCertTablesStack Amd64.x64Target Amd64.x64Layout Amd64.x64LegalTarget
      Amd64.x64LabelClean ic5Module ic5Tables [] [] 0 2048 :=
  LinkedCertTablesStack.ofCheckWithLabels ic5X64Hints (ic5X64AllCheck_parts ic5X64AllCheck_ok).1

private def ic5X64Code : List Kraken.X64.Directive := extractCode ic5X64CompileRes

private theorem ic5X64Code_noBareRel : Amd64.Native.noBareRelLabelProg ic5X64Code = true :=
  (ic5X64AllCheck_parts ic5X64AllCheck_ok).2

private def ic5X64RoBuilt (img : RoCodeImage) : Prop :=
  Amd64.Native.assembleX64RoCodeImage {} ic5Globals ic5X64Code ic5Rodata = .ok img

#guard (Amd64.Native.assembleX64RoCodeImage {} ic5Globals ic5X64Code ic5Rodata).isOk

private theorem ic5X64_entryLift {img : RoCodeImage} (hbuilt : ic5X64RoBuilt img) :
    Ic5EntryLift Amd64.Native.byteSemStack img := by
  intro f hf abi domOk Q has hrs hscr hstk hdomSub harenaSpec
  have hen : f.name ∈ ic5Globals := List.mem_map_of_mem hf
  obtain ⟨_, _, _, _, _, _, hcr, hrt, hsz63, _, _, _, hnx⟩ :=
    Amd64.Native.assembleX64RoCodeImage_spec {} ic5Globals ic5X64Code ic5Rodata img hbuilt
  have hentEx := (RoImageOk.of_nxValid hnx).entry_ok f.name hen
  have hconfBase := Amd64.Native.x64_conformingCallStack_of_dom (abi := abi)
    (maxBytes := maxNativeArenaBytes) hcr hrt hsz63 hentEx (Nat.le_refl _) hstk
  have hconfEx : Amd64.Native.X64HostConfExStack img f.name abi domOk maxNativeStack :=
    fun ins hdom => hconfBase ins (hdomSub ins hdom)
  refine Amd64.Native.byteSemStack_of_roCodeImage (nX := 0) hbuilt
    (ic5_cert_bound_le ic5X64Cert hf) hscr ic5X64Code_noBareRel hconfEx fun baseAddr _ hfit => ?_
  obtain ⟨hprog, _, _, hload, _⟩ :=
    Amd64.Native.x64RoHostOfBuild_loaded {} ic5Globals ic5X64Code ic5Rodata img hbuilt
      baseAddr hfit
  let roDirs :=
    (Amd64.Native.assembleX64RoCodeImage_spec {} ic5Globals ic5X64Code ic5Rodata
      img hbuilt).choose
  have hinf : ic5X64Cert.code.IsInfixAt
      (Amd64.x64Target.mach.prog
        (Amd64.Native.x64RoHostOfBuild {} ic5Globals ic5X64Code ic5Rodata img hbuilt baseAddr))
      0 := ⟨roDirs, by rw [List.drop_zero]; exact hprog.symm⟩
  obtain ⟨_, hinfTbl⟩ := ic5_emitTables_infix_of_cert ic5X64Cert
  have htables := Amd64.Native.x64_tablesOk_of_roBuild ic5Globals ic5X64Code ic5Rodata img hbuilt
    baseAddr hfit hinfTbl ic5Tables_nonempty
  have hfn0 := ic5_fnSpecRoStack_of_cert Amd64.Native.x64Target_frameStackOk rfl ic5X64Cert _
    (img.roStateAt baseAddr) hinf hload.labels_unique htables hf
  rw [has, hrs] at hfn0
  exact ⟨_, hfn0, fun ins hdom inBufs scrBufs hin hms m hm _ =>
    harenaSpec ins hdom inBufs scrBufs hin hms m hm⟩

private theorem x64_seal_scatter_dispatch_byteSemStack
    {img : RoCodeImage} (hbuilt : ic5X64RoBuilt img)
    (ctxTag : UInt64) (hctx : ctxTag = 0 ∨ ctxTag = 1) :
    img.SpecStack Amd64.Native.byteSemStack (sealScatterDom ctxTag)
      "bssl_aead_seal_scatter_dispatch" (sealScatterAbi ctxTag) (sealScatterPost ctxTag) :=
  ic5_seal_scatter_spec_of (ic5X64_entryLift hbuilt) ctxTag hctx

private theorem x64_open_gather_dispatch_byteSemStack
    {img : RoCodeImage} (hbuilt : ic5X64RoBuilt img)
    (ctxTag : UInt64) (hctx : ctxTag = 0 ∨ ctxTag = 1) :
    img.SpecStack Amd64.Native.byteSemStack (openGatherDom ctxTag)
      "bssl_aead_open_gather_dispatch" (openGatherAbi ctxTag) (openGatherPost ctxTag) :=
  ic5_open_gather_spec_of (ic5X64_entryLift hbuilt) ctxTag hctx

private theorem x64_ec_method_mul_dispatch_byteSemStack
    {img : RoCodeImage} (hbuilt : ic5X64RoBuilt img)
    (vtableTag group gScalar pScalar ctx : UInt64) (hvt : vtableTag = 0 ∨ vtableTag = 1) :
    img.SpecStack Amd64.Native.byteSemStack
      (ecMethodMulDom vtableTag group gScalar pScalar ctx)
      "bssl_ec_method_mul_dispatch"
      (ecMethodMulAbi vtableTag group gScalar pScalar ctx)
      (ecMethodMulPost vtableTag group gScalar pScalar ctx) :=
  ic5_ec_method_mul_spec_of (ic5X64_entryLift hbuilt) vtableTag group gScalar pScalar ctx hvt

private theorem x64_ic5_all_returns_byteSemStack
    {img : RoCodeImage} (hbuilt : ic5X64RoBuilt img) :
    Ic5AllReturnsProp Amd64.Native.byteSemStack img :=
  ic5_all_returns_of (ic5X64_entryLift hbuilt)

/-! ## 2. Live x86-64 ELF64 `.o` Emission, Soundness, & Clang C99 Harness -/

private def x64ElfInput : Asm.Elf64Input :=
  match packRodataImage ic5Rodata,
      Amd64.AsmV2.lowerDirectives ic5Globals ic5X64Code false true with
  | .ok packed, .ok lm => Amd64.AsmV2.toElf64InputRo lm packed
  | _, _ => default

private def x64ElfBytes : ByteArray :=
  match Asm.serializeElf64 x64ElfInput with
  | .ok bs => bs
  | .error _ => ByteArray.empty

#guard (Asm.serializeElf64 x64ElfInput).isOk

private theorem x64Elf_sound {bs : ByteArray}
    (hser : Asm.serializeElf64 x64ElfInput = .ok bs) :
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness x64ElfInput bs) :=
  AsmV2.Elf64Sound.serializeElf64_sound x64ElfInput bs hser

#eval show IO Unit from do
  let x64Obj := x64ElfBytes
  if x64Obj.isEmpty then
    throw <| IO.userError "x86-64 ELF64 object is empty"
  IO.FS.withTempDir fun dir => do
    let x64Path := dir / "ic5_x64.o"
    IO.FS.writeBinFile x64Path x64Obj
    let reOut ← IO.Process.output
      { cmd := "readelf", args := #["-W", "-S", "-s", x64Path.toString] }
    if reOut.exitCode != 0 then
      throw <| IO.userError s!"readelf failed:\n{reOut.stderr}"
    for needle in [ ".text", ".rodata", "bssl_ic5_method_desc"
                  , "bssl_aead_seal_scatter_dispatch"
                  , "bssl_aead_open_gather_dispatch"
                  , "bssl_ec_method_mul_dispatch" ] do
      if !containsSubstr reOut.stdout needle then
        throw <| IO.userError s!"readelf missing '{needle}':\n{reOut.stdout}"
    let wNonce : BitVec 64 := 0x1122334455667788#64
    let wIn : BitVec 64 := 0x0102030405060708#64
    let wExtra : BitVec 64 := 0xA0B0C0D0E0F00102#64
    let wAd : BitVec 64 := 0xCAFEBABEDEADBEEF#64
    let ct := (sealScatterCt wNonce wIn wExtra 8#64 8#64).toNat
    let tagAes := (sealScatterTag false wNonce wIn wExtra 8#64 8#64 wAd 8#64 8#64 16#64 0#64).toNat
    let tagCha := (sealScatterTag true wNonce wIn wExtra 8#64 8#64 wAd 8#64 8#64 16#64 1#64).toNat
    let openPt := (openGatherPt wNonce wIn 8#64 8#64).toNat
    let openTagAes := (openGatherTag false wIn wAd 8#64 8#64 0#64).toNat
    let openTagCha := (openGatherTag true wIn wAd 8#64 8#64 1#64).toNat
    let mulP256 := (ecMethodMulRes false 42#64 13#64 11#64 7#64 19#64 0#64).toNat
    let mulP384 := (ecMethodMulRes true 42#64 13#64 11#64 7#64 19#64 1#64).toNat
    let cHarness := s!"
#include <stdint.h>
extern uint64_t bssl_aead_seal_scatter_dispatch(
    uint64_t ctx, uint64_t *out, uint64_t *out_tag, uint64_t *out_tag_len,
    uint64_t max_out_tag_len, const uint64_t *nonce, uint64_t nonce_len,
    const uint64_t *in_buf, uint64_t in_len, const uint64_t *extra_in,
    uint64_t extra_in_len, const uint64_t *ad, uint64_t ad_len);
extern uint64_t bssl_aead_open_gather_dispatch(
    uint64_t ctx, uint64_t *out, const uint64_t *nonce, uint64_t nonce_len,
    const uint64_t *in_buf, uint64_t in_len, const uint64_t *in_tag,
    uint64_t in_tag_len, const uint64_t *ad, uint64_t ad_len);
extern uint64_t bssl_ec_method_mul_dispatch(
    uint64_t this_vtable, uint64_t group, uint64_t *r, uint64_t g_scalar,
    const uint64_t *p, uint64_t p_scalar, uint64_t ctx);
int main(void) \{
  uint64_t nonce = {wNonce.toNat}ULL, in_buf = {wIn.toNat}ULL;
  uint64_t extra = {wExtra.toNat}ULL, ad = {wAd.toNat}ULL;
  uint64_t out = 0, out_tag = 0, out_tag_len = 0;
  if (bssl_aead_seal_scatter_dispatch(0ULL, &out, &out_tag, &out_tag_len, 16ULL,
        &nonce, 8ULL, &in_buf, 8ULL, &extra, 8ULL, &ad, 8ULL) != 1ULL ||
      out != {ct}ULL || out_tag != {tagAes}ULL || out_tag_len != 16ULL) return 1;
  out = out_tag = out_tag_len = 0;
  if (bssl_aead_seal_scatter_dispatch(1ULL, &out, &out_tag, &out_tag_len, 16ULL,
        &nonce, 8ULL, &in_buf, 8ULL, &extra, 8ULL, &ad, 8ULL) != 1ULL ||
      out != {ct}ULL || out_tag != {tagCha}ULL || out_tag_len != 16ULL) return 2;
  uint64_t t0 = {openTagAes}ULL, t1 = {openTagCha}ULL, b0 = t0 ^ 1ULL, b1 = t1 ^ 1ULL, pt = 0;
  if (bssl_aead_open_gather_dispatch(0ULL, &pt, &nonce, 8ULL, &in_buf, 8ULL, &t0, 8ULL,
        &ad, 8ULL) != 0ULL || pt != {openPt}ULL) return 3;
  pt = 0;
  if (bssl_aead_open_gather_dispatch(0ULL, &pt, &nonce, 8ULL, &in_buf, 8ULL, &b0, 8ULL,
        &ad, 8ULL) == 0ULL || pt != {openPt}ULL) return 4;
  pt = 0;
  if (bssl_aead_open_gather_dispatch(1ULL, &pt, &nonce, 8ULL, &in_buf, 8ULL, &t1, 8ULL,
        &ad, 8ULL) != 0ULL || pt != {openPt}ULL) return 5;
  pt = 0;
  if (bssl_aead_open_gather_dispatch(1ULL, &pt, &nonce, 8ULL, &in_buf, 8ULL, &b1, 8ULL,
        &ad, 8ULL) == 0ULL || pt != {openPt}ULL) return 6;
  uint64_t p_word = 42ULL, r = 0;
  if (bssl_ec_method_mul_dispatch(0ULL, 7ULL, &r, 11ULL, &p_word, 13ULL, 19ULL) != {mulP256}ULL ||
      r != {mulP256}ULL) return 7;
  r = 0;
  if (bssl_ec_method_mul_dispatch(1ULL, 7ULL, &r, 11ULL, &p_word, 13ULL, 19ULL) != {mulP384}ULL ||
      r != {mulP384}ULL) return 8;
  return 0;
}
"
    let cPath := dir / "ic5_x64_harness.c"
    let binPath := dir / "ic5_x64_harness.bin"
    IO.FS.writeFile cPath cHarness
    let sanFlags := #[ "-std=c99", "-O2", "-fsanitize=undefined,address"
                     , "-fno-sanitize-recover=all", "-Wall", "-Wextra", "-Werror"
                     , cPath.toString, x64Path.toString, "-o", binPath.toString ]
    let mut linked := false
    for cc in ["clang", "gcc"] do
      if !linked then
        let ccOut ← IO.Process.output { cmd := cc, args := sanFlags }
        if ccOut.exitCode == 0 then linked := true
    if !linked then
      let gccOut ← IO.Process.output { cmd := "gcc", args := sanFlags }
      throw <| IO.userError s!"ASan+UBSan link failed:\n{gccOut.stderr}"
    let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
    if runOut.exitCode != 0 then
      throw <| IO.userError s!"ic5 x64 ASan+UBSan failed (rc={runOut.exitCode}):\n{runOut.stderr}"

/-! ## 3. `<= std3` Axiom Audit -/

#assert_std3 x64_ic5_all_returns_byteSemStack
#assert_std3 x64Elf_sound
#assert_std3 LeanQbe.T.Amd64.Native.byteSemStack_realize

end LeanQbeTest.T.Ic5StackArgsX64
