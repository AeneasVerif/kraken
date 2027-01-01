/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.RoLinkDualCommon
import LeanQbe.T.Arm64.Native.RealizeRo
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Spill
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.Native.ByteSemRo
meta import LeanQbe.T.Mix.RoLink
meta import LeanQbe.T.Native.RoPortable
meta import LeanQbeTest.T.RoLinkDualCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End AArch64 `MIX-1-2` SLRO `.rodata` + `CallTable` + `stackalloc` + `CodeMap` Test

Strictly arch-isolated leaf test (`0` Amd64/X64 imports, private imports only, `<= std3`)
certifying `roLinkUnit` and `openCallerUnit` from `RoLinkDualCommon` onto `Arm64.Native.byteSemRo`
and `execArm64CodeRo` (`LinkedCertTablesRo`, `Xcap.BridgeRo`, `RoCodeMap`, `WxStep.sealRX`, NX).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.RoLinkArm64Test

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Mix LeanQbe.T.Xcap LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native LeanQbe.T.Arm64.AsmV2
open LeanQbeTest.T.RoLinkDualCommon

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` X64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoX64OrVll "RoLinkArm64Test"
end

/-! ## 2. AArch64 `LinkedCertTablesRo`, `Xcap.BridgeRo`, `realizeRo`, & `CodeMap` -/

private def armMixHints : List armIsa.Hints :=
  by_elab
    return Lean.toExpr
      [Spill.hints armIsa fnMixAdd [], Spill.hints armIsa fnMixXor [],
       Spill.hints armIsa fnMixDispatch []]

private def armMixRaw : List Kraken.AArch64.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleRoAux armIsa armIsa.frame.raBytes [] [] 0 [mixTbl]
        roLinkMod.fns armMixHints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "armMixRaw compile failed: {e}"

private def armMixCert : LinkedCertTablesRo armTarget roLinkMod [mixTbl] [] [] 0 2048 :=
  mkSingleCertRo armTarget roLinkMod [mixTbl] [] armMixHints armMixRaw.1 armMixRaw.2
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)

private def armMixCodeLit : List Kraken.AArch64.Directive :=
  armMixRaw.1 ++ emitTables armIsa [mixTbl]

private theorem armMixCert_code_eq : armMixCert.code = armMixCodeLit := by
  simp [armMixCert, armMixCodeLit, mkSingleCertRo, LinkedCertTablesRo.ofSingle,
    LinkedCertTablesRo.code, LinkedCertTablesRo.compiled, linkCompiledListRo, CompiledRo.code,
    chunksFnCodeRo, compileCheckedRoLit]

private theorem armMix_abiClean : abiClean armMixCert.code = true := by
  rw [armMixCert_code_eq]; t_kernel_rfl

private theorem armMix_noLitAddr : noLitAddrProgRo armMixCert.code = true := by
  rw [armMixCert_code_eq]; t_kernel_rfl

private def armMixBuilt (img : RoCodeImage) : Prop :=
  (∃ ablob, assembleArm64RoCodeImage mixExports armMixCert.code roLinkMod.rodata =
    .ok (img, ablob)) ∧
  checkRoImgConforms img roLinkMod.rodata = true ∧
  img.nxValid (img.entries.map Prod.fst) = true ∧
  img.text.size < 2 ^ 32

private def armMixBuildOk : Bool :=
  match assembleArm64RoCodeImage mixExports armMixCodeLit roLinkMod.rodata with
  | .ok (img, _) =>
      img.nxValid mixExports && checkRoImgConforms img roLinkMod.rodata &&
        img.nxValid (img.entries.map Prod.fst) && decide (img.text.size < 2 ^ 32)
  | .error _ => false

#guard armMixBuildOk

private noncomputable def armMixRealization {img : RoCodeImage} (hbuilt : armMixBuilt img) :
    RealizationRo Arm64.Native.byteSemRo roLinkUnit :=
  Arm64.Native.realizeRo roLinkUnit armMixCert (by unfold maxNativeStack; decide)
    mixExports img hbuilt.1.choose hbuilt.1.choose_spec
    (RoImgConforms.of_check hbuilt.2.1) armMix_abiClean armMix_noLitAddr

private theorem armMix_byteSemRo_spec {img : RoCodeImage} (hbuilt : armMixBuilt img) :
    img.Spec Arm64.Native.byteSemRo mixRoDom "mix_ro_dispatch" mixRoAbi mixRoPost :=
  mix_byteSemRo_spec_of (armMixRealization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem armMix_execCertRo_exists {img : RoCodeImage} (hbuilt : armMixBuilt img)
    {ins : NativeInputs} (hdom : mixRoDom ins = true) :
    ∃ obs, (ExecCertRo.ofRealizationRo (armMixRealization hbuilt)).mayReturn
      "mix_ro_dispatch" mixRoAbi ins obs ∧ mixRoProc.post ins obs :=
  mix_execCertRo_exists_of (armMixRealization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom

private theorem armMix_execCertRo_even_00 {img : RoCodeImage} (hbuilt : armMixBuilt img) :
    ∃ obs, (ExecCertRo.ofRealizationRo (armMixRealization hbuilt)).mayReturn
      "mix_ro_dispatch" mixRoAbi #[[0x00]] obs ∧ obs.rc = 0x10#64 ∧ obs.outs = #[] :=
  mix_execCertRo_even_00_of (armMixRealization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem armMix_execCertRo_odd_01 {img : RoCodeImage} (hbuilt : armMixBuilt img) :
    ∃ obs, (ExecCertRo.ofRealizationRo (armMixRealization hbuilt)).mayReturn
      "mix_ro_dispatch" mixRoAbi #[[0x01]] obs ∧ obs.rc = 0x10#64 ∧ obs.outs = #[] :=
  mix_execCertRo_odd_01_of (armMixRealization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem armMix_execCertRo_even_02 {img : RoCodeImage} (hbuilt : armMixBuilt img) :
    ∃ obs, (ExecCertRo.ofRealizationRo (armMixRealization hbuilt)).mayReturn
      "mix_ro_dispatch" mixRoAbi #[[0x02]] obs ∧ obs.rc = 0x14#64 ∧ obs.outs = #[] :=
  mix_execCertRo_even_02_of (armMixRealization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private noncomputable def armAddrCodec : AddrCodec armTarget where
  toBits := Int64.toBitVec
  ofBits := Int64.ofBitVec
  of_to := Int64.ofBitVec_toBitVec

private theorem armMix_xcapBridgeRo_roundtrip {img : RoCodeImage} (hbuilt : armMixBuilt img)
    (baseAddr : Int64) (hAlign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hFit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let ablob := hbuilt.1.choose
    let h := arm64RoHostOfBuild mixExports armMixCert.code roLinkMod.rodata img ablob
      hbuilt.1.choose_spec baseAddr
    let ro := img.roStateAt baseAddr
    armTarget.FnSpecRo h ro "mix_ro_dispatch"
      (roLinkUnit.bodyEnv ro "mix_ro_dispatch" [i64, i64] [i64])
      (armMixCert.bound "mix_ro_dispatch") 0 := by
  intro ablob h ro
  obtain ⟨hprog, _, _, _, hload, hroOk⟩ :=
    arm64RoHostOfBuild_loaded mixExports armMixCert.code roLinkMod.rodata img ablob
      hbuilt.1.choose_spec baseAddr hAlign hFit
  have hinf : armMixCert.code.IsInfixAt h.prog 0 :=
    ⟨arm64RoTailDirs ablob, by rw [List.drop_zero, hprog]⟩
  have htablesOk : armTarget.TablesOk h [mixTbl] :=
    arm64_tablesOk_of_roBuild mixExports armMixCert.code roLinkMod.rodata img ablob
      hbuilt.1.choose_spec baseAddr hAlign hFit
      (armMixCert.tables_infix (k₀ := 0) ⟨[], List.append_nil _⟩)
  exact mix_xcapBridgeRo_roundtrip_of armAddrCodec armMixCert h ro hinf hload.labels_unique
    htablesOk hroOk ((RoImgConforms.of_check hbuilt.2.1) baseAddr hAlign hFit)

private theorem armMix_multiBRo_mono_and_wx : MixMultiBRoMonoProp execArm64CodeRo :=
  mix_multiBRo_mono_and_wx_of execArm64CodeRo

private theorem armMix_wxStep_sealRX_sub_and_nx :
    MixWxSealRxProp execArm64CodeRo (fun d => d.dmem) (fun d m => { d with dmem := m }) :=
  mix_wxStep_sealRX_sub_and_nx_of execArm64CodeRo (fun d => d.dmem)
    (fun d m => { d with dmem := m }) (fun _ _ => rfl)

private theorem armMix_concrete_codeMap_wx_nx {img : RoCodeImage} (hbuilt : armMixBuilt img)
    (d₀ : MachineData) (roExt : RoState) :
    MixConcreteCodeMapProp execArm64CodeRo (fun d => d.dmem) (fun d m => { d with dmem := m })
      img d₀ roExt := by
  obtain ⟨_, _, _, _, _, _, hcr, _, _, _, _, _, _, _, _, _, hnx⟩ :=
    assembleArm64RoCodeImage_spec mixExports armMixCert.code roLinkMod.rodata img
      hbuilt.1.choose hbuilt.1.choose_spec
  exact mix_concrete_codeMap_wx_nx_of execArm64CodeRo (fun d => d.dmem)
    (fun d m => { d with dmem := m }) (fun _ _ => rfl)
    hcr hnx hbuilt.2.1 hbuilt.2.2.1 hbuilt.2.2.2 d₀ roExt

/-! ## 3. Open External-Callee (`ext₀ ≠ []`) `realizeRoOpen`, `cptr_ext`, & `FnSpecRoAt` -/

private def armOpenAddHints : List armIsa.Hints :=
  by_elab return Lean.toExpr [Spill.hints armIsa fnMixAdd []]

private def armOpenAddRaw : List Kraken.AArch64.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleRoAux armIsa armIsa.frame.raBytes [] [] 0 []
        openAddMod.fns armOpenAddHints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "armOpenAddRaw compile failed: {e}"

private def armOpenAddCert : LinkedCertTablesRo armTarget openAddMod [] [] [] 0 2048 :=
  mkSingleCertRo armTarget openAddMod [] [] armOpenAddHints armOpenAddRaw.1 armOpenAddRaw.2
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)

private abbrev armOpenExt0 : List (SigEntry × Nat) :=
  openExt0Of (armOpenAddCert.bound "mix_add")

private def armOpenCallerHints : List armIsa.Hints :=
  by_elab return Lean.toExpr [Spill.hints armIsa fnOpenCall []]

private def armOpenCallerRaw : List Kraken.AArch64.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleRoAux armIsa armIsa.frame.raBytes armOpenExt0 [] 0 []
        openCallerMod.fns armOpenCallerHints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "armOpenCallerRaw compile failed: {e}"

private def armOpenCallerCompiled :
    CompiledRo armTarget armOpenExt0 [] 0 [] openCallerMod.fns armOpenCallerHints 2048 :=
  compileCheckedRoLit armTarget armOpenExt0 [] 0 [] openCallerMod.fns armOpenCallerHints 2048
    armOpenCallerRaw.1 armOpenCallerRaw.2 (by t_kernel_rfl) (by t_kernel_rfl)

private def armOpenCallerCert :
    LinkedCertTablesRo armTarget openCallerMod [] armOpenExt0 [] 0 2048 :=
  LinkedCertTablesRo.ofSingle armOpenCallerCompiled (by t_kernel_rfl)

private def armOpenCombinedCode : List Kraken.AArch64.Directive :=
  armOpenCallerCert.code ++ armOpenAddCert.code

private def armOpenCombinedLit : List Kraken.AArch64.Directive :=
  armOpenCallerRaw.1 ++ armOpenAddRaw.1

private theorem armOpenCombined_eq : armOpenCombinedCode = armOpenCombinedLit := by
  simp [armOpenCombinedCode, armOpenCombinedLit, armOpenCallerCert, armOpenAddCert, mkSingleCertRo,
    LinkedCertTablesRo.ofSingle, LinkedCertTablesRo.code, LinkedCertTablesRo.compiled,
    linkCompiledListRo, CompiledRo.code, chunksFnCodeRo, armOpenCallerCompiled,
    compileCheckedRoLit, emitTables]

private theorem armOpenCombined_abiClean : abiClean armOpenCombinedCode = true := by
  rw [armOpenCombined_eq]; t_kernel_rfl

private theorem armOpenCombined_noLitAddr : noLitAddrProgRo armOpenCombinedCode = true := by
  rw [armOpenCombined_eq]; t_kernel_rfl

private def armOpenBuilt (img : RoCodeImage) : Prop :=
  (∃ ablob, assembleArm64RoCodeImage openExports armOpenCombinedCode openCallerMod.rodata =
    .ok (img, ablob)) ∧
  checkRoImgConforms img openCallerMod.rodata = true

private def armOpenBuildOk : Bool :=
  match assembleArm64RoCodeImage openExports armOpenCombinedLit openCallerMod.rodata with
  | .ok (img, _) => img.nxValid openExports && checkRoImgConforms img openCallerMod.rodata
  | .error _ => false

#guard armOpenBuildOk

private theorem armOpen_add_fnSpecRo {img : RoCodeImage} (hbuilt : armOpenBuilt img)
    (baseAddr : Int64) (hAlign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hFit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let ablob := hbuilt.1.choose
    let h := arm64RoHostOfBuild openExports armOpenCombinedCode openCallerMod.rodata
      img ablob hbuilt.1.choose_spec baseAddr
    let ro := img.roStateAt baseAddr
    armTarget.FnSpecRo h ro "mix_add" (openCallerUnit.bodyEnv ro "mix_add" [i64, i64] [i64])
      (armOpenAddCert.bound "mix_add") 0 := by
  intro ablob h ro
  obtain ⟨hprog, _, _, _, hload, hroOk⟩ :=
    arm64RoHostOfBuild_loaded openExports armOpenCombinedCode openCallerMod.rodata img
      ablob hbuilt.1.choose_spec baseAddr hAlign hFit
  have hinfAdd : armOpenAddCert.code.IsInfixAt h.prog armOpenCallerCert.code.length :=
    ⟨arm64RoTailDirs ablob, by
      rw [hprog]; unfold armOpenCombinedCode; rw [List.append_assoc, List.drop_left]⟩
  exact open_add_fnSpecRo_of armOpenAddCert h ro armOpenCallerCert.code.length
    hinfAdd hload.labels_unique hroOk

private noncomputable def armOpenRealization {img : RoCodeImage} (hbuilt : armOpenBuilt img) :
    RealizationRo Arm64.Native.byteSemRo openCallerUnit :=
  Arm64.Native.realizeRoOpen openCallerUnit armOpenCallerCert (by unfold maxNativeStack; decide)
    armOpenCombinedCode 0 (Nat.zero_le _) ⟨armOpenAddCert.code, rfl⟩ openExports img
    hbuilt.1.choose hbuilt.1.choose_spec (RoImgConforms.of_check hbuilt.2)
    armOpenCombined_abiClean armOpenCombined_noLitAddr (openExt0_uniq _)
    (fun baseAddr hAlign hFit p hp => by
      simp only [armOpenExt0, openExt0Of, List.mem_singleton] at hp; subst hp
      exact armOpen_add_fnSpecRo hbuilt baseAddr hAlign hFit)

private theorem armOpen_byteSemRo_spec {img : RoCodeImage} (hbuilt : armOpenBuilt img) :
    img.Spec Arm64.Native.byteSemRo mixRoDom "open_ro_call" mixRoAbi openRoPost :=
  open_byteSemRo_spec_of (armOpenRealization hbuilt) (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem armOpen_cptr_ext_and_fnSpecRoAt {img : RoCodeImage} (hbuilt : armOpenBuilt img)
    (baseAddr : Int64) (hAlign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hFit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let ablob := hbuilt.1.choose
    let h := arm64RoHostOfBuild openExports armOpenCombinedCode openCallerMod.rodata
      img ablob hbuilt.1.choose_spec baseAddr
    let ro := img.roStateAt baseAddr
    let pc := armAddrCodec.toBits (armTarget.mach.labelAddr h "open_ro_call")
    armTarget.FnSpecRo h ro "open_ro_call"
      (openCallerUnit.bodyEnv ro "open_ro_call" [i64, i64] [i64])
      (armOpenCallerCompiled.bound "open_ro_call") 0 ∧
    FnSpecRoAt armTarget armAddrCodec h ro pc
      (openCallerUnit.bodyEnv ro "open_ro_call" [i64, i64] [i64])
      (armOpenCallerCert.bound "open_ro_call") 0 := by
  intro ablob h ro pc
  obtain ⟨hprog, _, _, _, hload, hroOk⟩ :=
    arm64RoHostOfBuild_loaded openExports armOpenCombinedCode openCallerMod.rodata img
      ablob hbuilt.1.choose_spec baseAddr hAlign hFit
  have hinfCert : armOpenCallerCert.code.IsInfixAt h.prog 0 :=
    ⟨armOpenAddCert.code ++ arm64RoTailDirs ablob, by
      rw [List.drop_zero, hprog]; unfold armOpenCombinedCode; rw [List.append_assoc]⟩
  have hinfComp : armOpenCallerCompiled.code.IsInfixAt h.prog 0 := by
    simpa [armOpenCallerCert, LinkedCertTablesRo.ofSingle, LinkedCertTablesRo.code,
      LinkedCertTablesRo.compiled, linkCompiledListRo, CompiledRo.code, chunksFnCodeRo]
      using hinfCert
  exact open_cptr_ext_and_fnSpecRoAt_of armAddrCodec armOpenCallerCompiled armOpenCallerCert h ro
    hinfComp hinfCert hload.labels_unique hroOk
    ((RoImgConforms.of_check hbuilt.2) baseAddr hAlign hFit)
    (armOpen_add_fnSpecRo hbuilt baseAddr hAlign hFit)

private theorem arm64_reloc_rodata_fail_closed :
    let rd : RodataDef := { name := "reloc_tbl", align := 8, items := [.fnPtr "foo"] }
    (Arm64.AsmV2.assembleDirectivesToElf64Ro [] [] [rd]).isOk = false ∧
    (Arm64.AsmV2.assembleArm64Ro [] [rd]).isOk = false :=
  ⟨Arm64.AsmV2.assembleDirectivesToElf64Ro_rejects_relocs [] [] _ true false none (by decide),
   Arm64.AsmV2.assembleArm64Ro_rejects_relocs [] _ {} (by decide)⟩

#assert_std3 LeanQbe.T.Arm64.Native.realizeRo
#assert_std3 LeanQbe.T.Arm64.Native.realizeRoOpen
#assert_std3 LeanQbe.T.Arm64.Native.arm64_tablesOk_of_roBuild
#assert_std3 LeanQbe.T.Native.RoImgConforms.of_check
#assert_std3 LeanQbe.T.Native.QbeUnitRo.bodyEnv_ok
#assert_std3 LeanQbe.T.Xcap.fnSpecRo_to_cptr
#assert_std3 LeanQbe.T.Xcap.cptr_to_fnSpecRo
#assert_std3 LeanQbe.T.Xcap.fnSpecRoAt_to_cptr
#assert_std3 LeanQbe.T.Xcap.cptr_to_fnSpecRoAt
#assert_std3 LeanQbe.T.Xcap.compiledRo_fnSpecRo_of_cptr_ext
#assert_std3 LeanQbe.T.Xcap.linkedCertTablesRo_fnSpecRo_of_cptr_ext
#assert_std3 LeanQbe.T.Xcap.linkedCertTablesRo_moduleOkRo_to_cptr
#assert_std3 LeanQbe.T.Mix.eventually_multiBRo_mono
#assert_std3 LeanQbe.T.Mix.RoCodeMap.entryAddr?_cons_mono
#assert_std3 LeanQbe.T.Mix.RoCodeMap.roState_cons_extends
#assert_std3 LeanQbe.T.Mix.RoCodeMap.roState_extends_ext
#assert_std3 LeanQbe.T.Mix.WxStep.wx_code_removed
#assert_std3 LeanQbe.T.Mix.WxStep.sealRX_frame_eq
#assert_std3 LeanQbe.T.Mix.WxStep.roPreserved
#assert_std3 LeanQbe.T.Mix.WxSteps.roPreserved
#assert_std3 LeanQbe.T.Mix.WxStep.nx_fault
#assert_std3 fnStackRoUdiv_wpRo_framecalc
#assert_std3 armMix_byteSemRo_spec
#assert_std3 armMix_execCertRo_exists
#assert_std3 armMix_execCertRo_even_00
#assert_std3 armMix_execCertRo_odd_01
#assert_std3 armMix_execCertRo_even_02
#assert_std3 armMix_xcapBridgeRo_roundtrip
#assert_std3 armMix_multiBRo_mono_and_wx
#assert_std3 armMix_wxStep_sealRX_sub_and_nx
#assert_std3 armMix_concrete_codeMap_wx_nx
#assert_std3 armOpen_byteSemRo_spec
#assert_std3 arm64_reloc_rodata_fail_closed
#assert_std3 armOpen_cptr_ext_and_fnSpecRoAt

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``bumpCellFn_wp_framed, ``c0_ro_lut_wpRo_framecalc
  , ``fnStackRoUdiv_wpRo_framecalc, ``fnMixDispatch_wpRo_framecalc
  , ``armMix_byteSemRo_spec, ``armMix_execCertRo_exists
  , ``armMix_execCertRo_even_00, ``armMix_execCertRo_odd_01, ``armMix_execCertRo_even_02
  , ``armMix_xcapBridgeRo_roundtrip, ``armMix_multiBRo_mono_and_wx
  , ``armMix_wxStep_sealRX_sub_and_nx, ``armMix_concrete_codeMap_wx_nx
  , ``armOpen_byteSemRo_spec, ``armOpen_cptr_ext_and_fnSpecRoAt ]

end LeanQbeTest.T.RoLinkArm64Test
