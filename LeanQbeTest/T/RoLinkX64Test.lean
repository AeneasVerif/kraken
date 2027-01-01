/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.RoLinkDualCommon
import LeanQbe.T.Amd64.Native.RealizeRo
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Spill
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.Native.ByteSemRo
meta import LeanQbe.T.Mix.RoLink
meta import LeanQbe.T.Native.RoPortable
meta import LeanQbeTest.T.RoLinkDualCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End x86-64 `MIX-1-2` SLRO `.rodata` + `CallTable` + `stackalloc` + `CodeMap` Test

Strictly arch-isolated leaf test (`0` Arm64 imports, private imports only, `<= std3`) certifying
`roLinkUnit` and `openCallerUnit` from `RoLinkDualCommon` onto `Amd64.Native.byteSemRo` and
`execX64CodeRo` (`LinkedCertTablesRo`, `Xcap.BridgeRo`, `RoCodeMap`, `WxStep.sealRX`, NX fault).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.RoLinkX64Test

open Kraken.X64
open LeanQbe.T LeanQbe.T.Mix LeanQbe.T.Xcap LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.AsmV2
open LeanQbeTest.T.RoLinkDualCommon

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` Arm64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "RoLinkX64Test"
end

/-! ## 2. x86-64 `LinkedCertTablesRo`, `Xcap.BridgeRo`, `realizeRo`, & `CodeMap` -/

private def x64MixHints : List x64Isa.Hints :=
  by_elab
    return Lean.toExpr
      [Spill.hints x64Isa fnMixAdd [], Spill.hints x64Isa fnMixXor [],
       Spill.hints x64Isa fnMixDispatch []]

private def x64MixRaw : List Kraken.X64.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleRoAux x64Isa x64Isa.frame.raBytes [] [] 0 [mixTbl]
        roLinkMod.fns x64MixHints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "x64MixRaw compile failed: {e}"

private def x64MixCert : LinkedCertTablesRo x64Target roLinkMod [mixTbl] [] [] 0 2048 :=
  mkSingleCertRo x64Target roLinkMod [mixTbl] [] x64MixHints x64MixRaw.1 x64MixRaw.2
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)

private def x64MixCodeLit : List Kraken.X64.Directive :=
  x64MixRaw.1 ++ emitTables x64Isa [mixTbl]

private theorem x64MixCert_code_eq : x64MixCert.code = x64MixCodeLit := by
  simp [x64MixCert, x64MixCodeLit, mkSingleCertRo, LinkedCertTablesRo.ofSingle,
    LinkedCertTablesRo.code, LinkedCertTablesRo.compiled, linkCompiledListRo, CompiledRo.code,
    chunksFnCodeRo, compileCheckedRoLit]

private theorem x64Mix_abiClean : abiClean x64MixCert.code = true := by
  rw [x64MixCert_code_eq]; t_kernel_rfl

private theorem x64Mix_noBareRel : noBareRelLabelProg x64MixCert.code = true := by
  rw [x64MixCert_code_eq]; t_kernel_rfl

private def x64MixBuilt (img : RoCodeImage) : Prop :=
  assembleX64RoCodeImage {} mixExports x64MixCert.code roLinkMod.rodata = .ok img ∧
  checkRoImgConforms img roLinkMod.rodata = true ∧
  img.nxValid (img.entries.map Prod.fst) = true ∧
  img.text.size < 2 ^ 32

private def x64MixBuildOk : Bool :=
  match assembleX64RoCodeImage {} mixExports x64MixCodeLit roLinkMod.rodata with
  | .ok img =>
      img.nxValid mixExports && checkRoImgConforms img roLinkMod.rodata &&
        img.nxValid (img.entries.map Prod.fst) && decide (img.text.size < 2 ^ 32)
  | .error _ => false

#guard x64MixBuildOk

private noncomputable def x64MixRealization {img : RoCodeImage} (hbuilt : x64MixBuilt img) :
    RealizationRo Amd64.Native.byteSemRo roLinkUnit :=
  Amd64.Native.realizeRo roLinkUnit x64MixCert (by unfold maxNativeStack; decide)
    mixExports img hbuilt.1 (RoImgConforms.of_check hbuilt.2.1) x64Mix_abiClean x64Mix_noBareRel
    mixTbl_nonempty

private theorem x64Mix_byteSemRo_spec {img : RoCodeImage} (hbuilt : x64MixBuilt img) :
    img.Spec Amd64.Native.byteSemRo mixRoDom "mix_ro_dispatch" mixRoAbi mixRoPost :=
  mix_byteSemRo_spec_of (x64MixRealization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem x64Mix_execCertRo_exists {img : RoCodeImage} (hbuilt : x64MixBuilt img)
    {ins : NativeInputs} (hdom : mixRoDom ins = true) :
    ∃ obs, (ExecCertRo.ofRealizationRo (x64MixRealization hbuilt)).mayReturn
      "mix_ro_dispatch" mixRoAbi ins obs ∧ mixRoProc.post ins obs :=
  mix_execCertRo_exists_of (x64MixRealization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom

private theorem x64Mix_execCertRo_even_00 {img : RoCodeImage} (hbuilt : x64MixBuilt img) :
    ∃ obs, (ExecCertRo.ofRealizationRo (x64MixRealization hbuilt)).mayReturn
      "mix_ro_dispatch" mixRoAbi #[[0x00]] obs ∧ obs.rc = 0x10#64 ∧ obs.outs = #[] :=
  mix_execCertRo_even_00_of (x64MixRealization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem x64Mix_execCertRo_odd_01 {img : RoCodeImage} (hbuilt : x64MixBuilt img) :
    ∃ obs, (ExecCertRo.ofRealizationRo (x64MixRealization hbuilt)).mayReturn
      "mix_ro_dispatch" mixRoAbi #[[0x01]] obs ∧ obs.rc = 0x10#64 ∧ obs.outs = #[] :=
  mix_execCertRo_odd_01_of (x64MixRealization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem x64Mix_execCertRo_even_02 {img : RoCodeImage} (hbuilt : x64MixBuilt img) :
    ∃ obs, (ExecCertRo.ofRealizationRo (x64MixRealization hbuilt)).mayReturn
      "mix_ro_dispatch" mixRoAbi #[[0x02]] obs ∧ obs.rc = 0x14#64 ∧ obs.outs = #[] :=
  mix_execCertRo_even_02_of (x64MixRealization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private noncomputable def x64AddrCodec : AddrCodec x64Target where
  toBits := Int64.toBitVec
  ofBits := Int64.ofBitVec
  of_to := Int64.ofBitVec_toBitVec

private theorem x64Mix_xcapBridgeRo_roundtrip {img : RoCodeImage} (hbuilt : x64MixBuilt img)
    (baseAddr : Int64) (hAlign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hFit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let h := x64RoHostOfBuild {} mixExports x64MixCert.code roLinkMod.rodata img hbuilt.1 baseAddr
    let ro := img.roStateAt baseAddr
    x64Target.FnSpecRo h ro "mix_ro_dispatch"
      (roLinkUnit.bodyEnv ro "mix_ro_dispatch" [i64, i64] [i64])
      (x64MixCert.bound "mix_ro_dispatch") 0 := by
  intro h ro
  obtain ⟨hprog, _, _, hload, hroOk⟩ :=
    x64RoHostOfBuild_loaded {} mixExports x64MixCert.code roLinkMod.rodata img hbuilt.1
      baseAddr hFit
  have hinf : x64MixCert.code.IsInfixAt h.prog 0 :=
    ⟨(assembleX64RoCodeImage_spec {} mixExports x64MixCert.code
        roLinkMod.rodata img hbuilt.1).choose, by rw [List.drop_zero, hprog]⟩
  have htablesOk : x64Target.TablesOk h [mixTbl] :=
    x64_tablesOk_of_roBuild mixExports x64MixCert.code roLinkMod.rodata img hbuilt.1
      baseAddr hFit (x64MixCert.tables_infix (k₀ := 0) ⟨[], List.append_nil _⟩) mixTbl_nonempty
  exact mix_xcapBridgeRo_roundtrip_of x64AddrCodec x64MixCert h ro hinf hload.labels_unique
    htablesOk hroOk ((RoImgConforms.of_check hbuilt.2.1) baseAddr hAlign hFit)

private theorem x64Mix_multiBRo_mono_and_wx : MixMultiBRoMonoProp execX64CodeRo :=
  mix_multiBRo_mono_and_wx_of execX64CodeRo

private theorem x64Mix_wxStep_sealRX_sub_and_nx :
    MixWxSealRxProp execX64CodeRo (fun d => d.dmem) (fun d m => { d with dmem := m }) :=
  mix_wxStep_sealRX_sub_and_nx_of execX64CodeRo (fun d => d.dmem)
    (fun d m => { d with dmem := m }) (fun _ _ => rfl)

private theorem x64Mix_concrete_codeMap_wx_nx {img : RoCodeImage} (hbuilt : x64MixBuilt img)
    (d₀ : MachineData) (roExt : RoState) :
    MixConcreteCodeMapProp execX64CodeRo (fun d => d.dmem) (fun d m => { d with dmem := m })
      img d₀ roExt := by
  have hsp := assembleX64RoCodeImage_spec {} mixExports x64MixCert.code roLinkMod.rodata img
    hbuilt.1
  rcases hsp.choose_spec.choose_spec with ⟨_, _, _, _, hcr, _, _, _, _, _, hnx⟩
  exact mix_concrete_codeMap_wx_nx_of execX64CodeRo (fun d => d.dmem)
    (fun d m => { d with dmem := m }) (fun _ _ => rfl)
    hcr hnx hbuilt.2.1 hbuilt.2.2.1 hbuilt.2.2.2 d₀ roExt

/-! ## 3. Open External-Callee (`ext₀ ≠ []`) `realizeRoOpen`, `cptr_ext`, & `FnSpecRoAt` -/

private def x64OpenAddHints : List x64Isa.Hints :=
  by_elab return Lean.toExpr [Spill.hints x64Isa fnMixAdd []]

private def x64OpenAddRaw : List Kraken.X64.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleRoAux x64Isa x64Isa.frame.raBytes [] [] 0 []
        openAddMod.fns x64OpenAddHints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "x64OpenAddRaw compile failed: {e}"

private def x64OpenAddCert : LinkedCertTablesRo x64Target openAddMod [] [] [] 0 2048 :=
  mkSingleCertRo x64Target openAddMod [] [] x64OpenAddHints x64OpenAddRaw.1 x64OpenAddRaw.2
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)

private abbrev x64OpenExt0 : List (SigEntry × Nat) :=
  openExt0Of (x64OpenAddCert.bound "mix_add")

private def x64OpenCallerHints : List x64Isa.Hints :=
  by_elab return Lean.toExpr [Spill.hints x64Isa fnOpenCall []]

private def x64OpenCallerRaw : List Kraken.X64.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleRoAux x64Isa x64Isa.frame.raBytes x64OpenExt0 [] 0 []
        openCallerMod.fns x64OpenCallerHints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "x64OpenCallerRaw compile failed: {e}"

private def x64OpenCallerCompiled :
    CompiledRo x64Target x64OpenExt0 [] 0 [] openCallerMod.fns x64OpenCallerHints 2048 :=
  compileCheckedRoLit x64Target x64OpenExt0 [] 0 [] openCallerMod.fns x64OpenCallerHints 2048
    x64OpenCallerRaw.1 x64OpenCallerRaw.2 (by t_kernel_rfl) (by t_kernel_rfl)

private def x64OpenCallerCert :
    LinkedCertTablesRo x64Target openCallerMod [] x64OpenExt0 [] 0 2048 :=
  LinkedCertTablesRo.ofSingle x64OpenCallerCompiled (by t_kernel_rfl)

private def x64OpenCombinedCode : List Kraken.X64.Directive :=
  x64OpenCallerCert.code ++ x64OpenAddCert.code

private def x64OpenCombinedLit : List Kraken.X64.Directive :=
  x64OpenCallerRaw.1 ++ x64OpenAddRaw.1

private theorem x64OpenCombined_eq : x64OpenCombinedCode = x64OpenCombinedLit := by
  simp [x64OpenCombinedCode, x64OpenCombinedLit, x64OpenCallerCert, x64OpenAddCert, mkSingleCertRo,
    LinkedCertTablesRo.ofSingle, LinkedCertTablesRo.code, LinkedCertTablesRo.compiled,
    linkCompiledListRo, CompiledRo.code, chunksFnCodeRo, x64OpenCallerCompiled,
    compileCheckedRoLit, emitTables]

private theorem x64OpenCombined_abiClean : abiClean x64OpenCombinedCode = true := by
  rw [x64OpenCombined_eq]; t_kernel_rfl

private theorem x64OpenCombined_noBareRel : noBareRelLabelProg x64OpenCombinedCode = true := by
  rw [x64OpenCombined_eq]; t_kernel_rfl

private def x64OpenBuilt (img : RoCodeImage) : Prop :=
  assembleX64RoCodeImage {} openExports x64OpenCombinedCode openCallerMod.rodata = .ok img ∧
  checkRoImgConforms img openCallerMod.rodata = true

private def x64OpenBuildOk : Bool :=
  match assembleX64RoCodeImage {} openExports x64OpenCombinedLit openCallerMod.rodata with
  | .ok img => img.nxValid openExports && checkRoImgConforms img openCallerMod.rodata
  | .error _ => false

#guard x64OpenBuildOk

private theorem x64Open_add_fnSpecRo {img : RoCodeImage} (hbuilt : x64OpenBuilt img)
    (baseAddr : Int64) (hFit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let h := x64RoHostOfBuild {} openExports x64OpenCombinedCode openCallerMod.rodata
      img hbuilt.1 baseAddr
    let ro := img.roStateAt baseAddr
    x64Target.FnSpecRo h ro "mix_add" (openCallerUnit.bodyEnv ro "mix_add" [i64, i64] [i64])
      (x64OpenAddCert.bound "mix_add") 0 := by
  intro h ro
  obtain ⟨hprog, _, _, hload, hroOk⟩ :=
    x64RoHostOfBuild_loaded {} openExports x64OpenCombinedCode openCallerMod.rodata img
      hbuilt.1 baseAddr hFit
  let roDirs := (assembleX64RoCodeImage_spec {} openExports x64OpenCombinedCode
    openCallerMod.rodata img hbuilt.1).choose
  have hinfAdd : x64OpenAddCert.code.IsInfixAt h.prog x64OpenCallerCert.code.length :=
    ⟨roDirs, by
      rw [hprog]; unfold x64OpenCombinedCode; rw [List.append_assoc, List.drop_left]; rfl⟩
  exact open_add_fnSpecRo_of x64OpenAddCert h ro x64OpenCallerCert.code.length
    hinfAdd hload.labels_unique hroOk

private noncomputable def x64OpenRealization {img : RoCodeImage} (hbuilt : x64OpenBuilt img) :
    RealizationRo Amd64.Native.byteSemRo openCallerUnit :=
  Amd64.Native.realizeRoOpen openCallerUnit x64OpenCallerCert (by unfold maxNativeStack; decide)
    x64OpenCombinedCode 0 (Nat.zero_le _) ⟨x64OpenAddCert.code, rfl⟩ openExports img hbuilt.1
    (RoImgConforms.of_check hbuilt.2) x64OpenCombined_abiClean x64OpenCombined_noBareRel
    (fun _ h => nomatch h) (openExt0_uniq _)
    (fun baseAddr _ hFit p hp => by
      simp only [x64OpenExt0, openExt0Of, List.mem_singleton] at hp; subst hp
      exact x64Open_add_fnSpecRo hbuilt baseAddr hFit)

private theorem x64Open_byteSemRo_spec {img : RoCodeImage} (hbuilt : x64OpenBuilt img) :
    img.Spec Amd64.Native.byteSemRo mixRoDom "open_ro_call" mixRoAbi openRoPost :=
  open_byteSemRo_spec_of (x64OpenRealization hbuilt) (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem x64Open_cptr_ext_and_fnSpecRoAt {img : RoCodeImage} (hbuilt : x64OpenBuilt img)
    (baseAddr : Int64) (hAlign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hFit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let h := x64RoHostOfBuild {} openExports x64OpenCombinedCode openCallerMod.rodata
      img hbuilt.1 baseAddr
    let ro := img.roStateAt baseAddr
    let pc := x64AddrCodec.toBits (x64Target.mach.labelAddr h "open_ro_call")
    x64Target.FnSpecRo h ro "open_ro_call"
      (openCallerUnit.bodyEnv ro "open_ro_call" [i64, i64] [i64])
      (x64OpenCallerCompiled.bound "open_ro_call") 0 ∧
    FnSpecRoAt x64Target x64AddrCodec h ro pc
      (openCallerUnit.bodyEnv ro "open_ro_call" [i64, i64] [i64])
      (x64OpenCallerCert.bound "open_ro_call") 0 := by
  intro h ro pc
  obtain ⟨hprog, _, _, hload, hroOk⟩ :=
    x64RoHostOfBuild_loaded {} openExports x64OpenCombinedCode openCallerMod.rodata img
      hbuilt.1 baseAddr hFit
  let roDirs := (assembleX64RoCodeImage_spec {} openExports x64OpenCombinedCode
    openCallerMod.rodata img hbuilt.1).choose
  have hinfCert : x64OpenCallerCert.code.IsInfixAt h.prog 0 :=
    ⟨x64OpenAddCert.code ++ roDirs, by
      rw [List.drop_zero, hprog]; unfold x64OpenCombinedCode; rw [List.append_assoc]; rfl⟩
  have hinfComp : x64OpenCallerCompiled.code.IsInfixAt h.prog 0 := by
    simpa [x64OpenCallerCert, LinkedCertTablesRo.ofSingle, LinkedCertTablesRo.code,
      LinkedCertTablesRo.compiled, linkCompiledListRo, CompiledRo.code, chunksFnCodeRo]
      using hinfCert
  exact open_cptr_ext_and_fnSpecRoAt_of x64AddrCodec x64OpenCallerCompiled x64OpenCallerCert h ro
    hinfComp hinfCert hload.labels_unique hroOk
    ((RoImgConforms.of_check hbuilt.2) baseAddr hAlign hFit)
    (x64Open_add_fnSpecRo hbuilt baseAddr hFit)

private theorem x64_reloc_rodata_fail_closed :
    let rd : RodataDef := { name := "reloc_tbl", align := 8, items := [.fnPtr "foo"] }
    (Amd64.AsmV2.assembleDirectivesToElf64Ro [] [] [rd]).isOk = false :=
  Amd64.AsmV2.assembleDirectivesToElf64Ro_rejects_relocs [] [] _ true false none (by decide)

#assert_std3 LeanQbe.T.Amd64.Native.realizeRo
#assert_std3 LeanQbe.T.Amd64.Native.realizeRoOpen
#assert_std3 LeanQbe.T.Amd64.Native.x64_tablesOk_of_roBuild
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
#assert_std3 x64Mix_byteSemRo_spec
#assert_std3 x64Mix_execCertRo_exists
#assert_std3 x64Mix_execCertRo_even_00
#assert_std3 x64Mix_execCertRo_odd_01
#assert_std3 x64Mix_execCertRo_even_02
#assert_std3 x64Mix_xcapBridgeRo_roundtrip
#assert_std3 x64Mix_multiBRo_mono_and_wx
#assert_std3 x64Mix_wxStep_sealRX_sub_and_nx
#assert_std3 x64Mix_concrete_codeMap_wx_nx
#assert_std3 x64Open_byteSemRo_spec
#assert_std3 x64_reloc_rodata_fail_closed
#assert_std3 x64Open_cptr_ext_and_fnSpecRoAt

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``bumpCellFn_wp_framed, ``c0_ro_lut_wpRo_framecalc
  , ``fnStackRoUdiv_wpRo_framecalc, ``fnMixDispatch_wpRo_framecalc
  , ``x64Mix_byteSemRo_spec, ``x64Mix_execCertRo_exists
  , ``x64Mix_execCertRo_even_00, ``x64Mix_execCertRo_odd_01, ``x64Mix_execCertRo_even_02
  , ``x64Mix_xcapBridgeRo_roundtrip, ``x64Mix_multiBRo_mono_and_wx
  , ``x64Mix_wxStep_sealRX_sub_and_nx, ``x64Mix_concrete_codeMap_wx_nx
  , ``x64Open_byteSemRo_spec, ``x64Open_cptr_ext_and_fnSpecRoAt ]

end LeanQbeTest.T.RoLinkX64Test
