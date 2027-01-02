/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.CallTableDualCommon
import LeanQbe.T.Amd64.Frame
import LeanQbe.T.Amd64.FrameLemmas
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
import LeanQbe.T.Amd64.AsmV2.CodeImageBridge
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Native.AbiClean
import LeanQbe.T.Amd64.Native.ByteSemDecode
import LeanQbe.T.Amd64.Native.ByteSemInterp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Spill
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.CallTableDualCommon
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Amd64 8-Byte `.text` Trampoline Tables & Non-Relaxable `ElfLower` Tests (`CallTableX64Test`)

Strictly x86-64 arch-isolated leaf test (`0` Arm64 imports, `0` `public import`, `<= std3`)
instantiating `CallTableDualCommon` onto `x64Target`, Pitfall 3 `ElfLower` surgical pinning,
`x64_native_image`, Intel XED trampoline decoding, and `#assert_std3` audits.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CallTableX64Test

open Kraken.X64
open Kraken LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbeTest.T.CallTableDualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "CallTableX64Test"
end

/-! ## 1. `x64Frame` Configuration & Trampoline Emission -/

private theorem x64Frame_table_config :
    x64Frame.callIdxReg? = some .rax ∧ x64Frame.tableStride = 8 ∧
    x64Frame.emitTable arithTbl =
      [.label "arith_tbl", x64JmpD "fn_inc", x64NopD 3, x64JmpD "fn_dec", x64NopD 3] ∧
    (x64Frame.callTable "arith_tbl" .rax).length = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. Real x86-64 `Rega` + `x64LayoutDirs` Lowering & `x64UniformLayout` Soundness -/

private def incHints : x64Target.toIsa.Hints :=
  { dest := .node none (.node (some (.gpr .rax)) .empty .empty) .empty }

private def decHints : x64Target.toIsa.Hints := incHints
private def dispatchHints : x64Target.toIsa.Hints := {}

private def dispatchLiveHints : x64Target.toIsa.Hints :=
  { saved := [.rbx]
    pre := .node (some { clearFlags := false, moves := [.mov .rbx .rdx] }) .empty .empty
    dest := .node none .empty (.node none (.node (some (.gpr .rax)) .empty .empty) .empty) }

#guard (Rega.lowerFlatFnTables x64Isa (Spill.hints x64Isa dispatchLiveFlat.toFn)
  arithExt dispatchLiveFlat [arithTbl]).isOk

private abbrev incCode : List Directive :=
  lowerFlatPost x64Target.toIsa incHints emptyExt incFlat []
private abbrev decCode : List Directive :=
  lowerFlatPost x64Target.toIsa decHints emptyExt decFlat []
private abbrev dispatchCode : List Directive :=
  lowerFlatPost x64Target.toIsa dispatchHints arithExt dispatchI32Flat [arithTbl]
private abbrev dispatchLiveCode : List Directive :=
  lowerFlatPost x64Target.toIsa dispatchLiveHints arithExt dispatchLiveFlat [arithTbl]
private abbrev tblCode : List Directive := x64Frame.emitTable arithTbl

private def callTblProg : Kraken.X64.Program :=
  incCode ++ decCode ++ dispatchCode ++ dispatchLiveCode ++ tblCode

private theorem callTblProg_abiClean : abiClean callTblProg = true := by t_kernel_rfl
private theorem callTblProg_noBareRel : noBareRelLabelProg callTblProg = true := by t_kernel_rfl

local instance : PostPairOkTables x64Target where
  label_mem _ := PostPairOk.label_mem (T := x64Target)
  lowerFn_tables_correct _ := x64_postPair_lowerFn_tables_correct

private theorem callTblProg_fnSpecs (h : _root_.Host) (hprog : h.prog = callTblProg)
    (hu : @_root_.Host.LabelsUnique h) (htables : x64Target.TablesOk h [arithTbl]) :
    x64Target.FnSpec h "dispatch" (Func.spec arithEnv dispatchI32Flat.toFn.body)
      (Rega.effFrame x64Target.toIsa dispatchHints arithExt [arithTbl] + 8) 0 ∧
    x64Target.FnSpec h "dispatch_live" (Func.spec arithEnv dispatchLiveFlat.toFn.body)
      (Rega.effFrame x64Target.toIsa dispatchLiveHints arithExt [arithTbl] + 8) 0 :=
  prog5_fnSpecs (T := x64Target) incHints decHints dispatchHints dispatchLiveHints
    dispatchI32Flat dispatchLiveFlat arithEnv (fun _ _ _ _ => arithEnv_inc)
    (fun _ _ _ _ => arithEnv_dec) dispatchI32Flat_wf dispatchLiveFlat_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) h hprog hu htables

private theorem callTblProg_uniform_fnSpecs :
    let h := x64Layout.layoutOf callTblProg (by t_kernel_rfl)
    x64Target.TablesOk h [arithTbl] ∧
    x64Target.FnSpec h "dispatch" (Func.spec arithEnv dispatchI32Flat.toFn.body)
      (Rega.effFrame x64Target.toIsa dispatchHints arithExt [arithTbl] + 8) 0 ∧
    x64Target.FnSpec h "dispatch_live" (Func.spec arithEnv dispatchLiveFlat.toFn.body)
      (Rega.effFrame x64Target.toIsa dispatchLiveHints arithExt [arithTbl] + 8) 0 := by
  have hsmall : x64ProgSmall callTblProg = true := by t_kernel_rfl
  have hnd : x64Layout.labelsNodup callTblProg = true := by t_kernel_rfl
  let h := x64Layout.layoutOf callTblProg hsmall
  have hu : @_root_.Host.LabelsUnique h := x64Layout.labelsUnique_layoutOf hsmall hnd
  have htables : x64Target.TablesOk h [arithTbl] :=
    x64_tablesOk_of_uniformLayout h [arithTbl] rfl hu fun tbl htbl => by
      simp only [List.mem_singleton] at htbl; subst htbl
      exact ⟨_, infix_tail5 incCode decCode dispatchCode dispatchLiveCode tblCode⟩
  exact ⟨htables, callTblProg_fnSpecs h rfl hu htables⟩

/-! ## 3. Pitfall 3 Regression: `ElfLower` Pins Close-Range Trampoline Jumps -/

private def closeTblPrefix : Kraken.X64.Program :=
  [.label "local_branch", x64JmpD "L_after", x64NopD 1, .label "L_after",
   .instr (.regular .W64 .W64 .ret)]

private def closeTblProg : Kraken.X64.Program :=
  closeTblPrefix ++ incCode ++ decCode ++ dispatchCode ++ tblCode

private def closeTblGlobals : List String := ["local_branch", "fn_inc", "fn_dec", "dispatch"]

run_meta do
  for loopAlign in [false, true] do
    let lm ← match lowerDirectives closeTblGlobals closeTblProg loopAlign true with
      | .ok m => pure m
      | .error e => throwError "lowerDirectives (loopAlign={loopAlign}) failed: {e}"
    unless lm.relocs.isEmpty do
      throwError "lowerDirectives (loopAlign={loopAlign}) emitted unexpected relocs"
    let some tblOff := (lm.labels.find? (·.name == "arith_tbl")).map (·.offset)
      | throwError "missing arith_tbl label"
    for base in [tblOff, tblOff + 8] do
      unless lm.bytes.get! base == 0xE9 && lm.bytes.get! (base + 5) == 0x0F &&
          lm.bytes.get! (base + 6) == 0x1F && lm.bytes.get! (base + 7) == 0x00 do
        throwError "Pitfall 3 regression (loopAlign={loopAlign}): slot not 8B [E9..; 0F 1F 00]"
    let some lbOff := (lm.labels.find? (·.name == "local_branch")).map (·.offset)
      | throwError "missing local_branch label"
    unless lm.bytes.get! lbOff == 0xEB do
      throwError "surgical pinning check failed (loopAlign={loopAlign}): local jmp did not relax"

private theorem closeTblProg_elfLower_tablesOk (lm : ElfLoweredModule)
    (h : lowerDirectives closeTblGlobals closeTblProg false true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ (rc : RelaxChoices) (hsmall :
        ((mkX64V2Layout rc closeTblProg baseAddr).apply closeTblProg).sizeBefore
          closeTblProg.length < 2 ^ 64),
      let layout := mkX64V2Layout rc closeTblProg baseAddr
      let host := mkX64V2Host closeTblProg layout hsmall
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        closeTblProg layout (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      x64Target.TablesOk host [arithTbl] := by
  obtain ⟨rc, _, hpin, ⟨hsmall, hu⟩, href⟩ :=
    lowerDirectives_closed_sound_pinned closeTblGlobals closeTblProg true lm h hno baseAddr
  refine ⟨rc, hsmall, href,
    x64_tablesOk_of_pinned_v2Layout (rc := rc) (prog := closeTblProg) (baseAddr := baseAddr)
      rfl rfl hu (fun i f hjmp hnop => ?_) (fun tbl htbl => ?_)⟩
  · obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hjmp
    exact hpin i hi (by
      show isPinnedTableJmp closeTblProg[i] closeTblProg[i + 1]? = true
      rw [heq, hnop]; rfl)
  · simp only [List.mem_singleton] at htbl; subst htbl
    exact ⟨by decide, _, infix_tail5 closeTblPrefix incCode decCode dispatchCode tblCode⟩

private theorem closeTblProg_elfLower_aligned_pinned (lm : ElfLoweredModule)
    (h : lowerDirectives closeTblGlobals closeTblProg true true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ (rc : RelaxChoices) (dirsAligned : List Directive),
      DirsNopPadded closeTblProg dirsAligned ∧
      (∀ (i : Nat) (hi : i < closeTblProg.length),
        isPinnedTableJmp closeTblProg[i] closeTblProg[i + 1]? = true →
        rc.isShortBranch (brIdxAt closeTblProg i 0) = false) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirsAligned (mkX64V2Layout rc dirsAligned baseAddr)
        (CodeBlob.mkChecked .x86_64 lm.bytes) := by
  obtain ⟨rc, dirsAligned, hpad, _, hpin, _, href⟩ :=
    lowerDirectives_closed_sound_aligned_pinned closeTblGlobals closeTblProg true lm h hno baseAddr
  exact ⟨rc, dirsAligned, hpad, hpin, href⟩

private def closeTblPinnedRc : RelaxChoices :=
  { shortBranches := #[true, false, false], alignLoopHeaders := false }

private def closeTblCorruptedRc : RelaxChoices :=
  { shortBranches := #[true, true, false], alignLoopHeaders := false }

private theorem closeTbl_strides_pinned_ok :
    checkTableStrides closeTblPinnedRc closeTblProg [arithTbl] = true := rfl

private theorem closeTbl_strides_corrupted_reject :
    checkTableStrides closeTblCorruptedRc closeTblProg [arithTbl] = false := rfl

/-! ## 4. End-to-End `x64_native_image` + `x64_tablesOk_of_codeImage` + `FnSpec` (`<= std3`) -/

x64_native_image callTblImg := callTblProg exports ["fn_inc", "fn_dec", "dispatch", "dispatch_live"]
x64_native_image closeTblImg (rc := closeTblPinnedRc) := closeTblProg
  exports ["local_branch", "fn_inc", "fn_dec", "dispatch"]

private theorem callTblImg_tablesOk (base : Int64)
    (hfit : base.toUInt64.toNat + callTblImg.text.size < 2 ^ 64) :
    x64Target.TablesOk (callTblImg.hostOf base) [arithTbl] :=
  x64_tablesOk_of_codeImage (callTblImg.loaded base hfit).2 rfl rfl rfl

private theorem closeTblImg_tablesOk (base : Int64)
    (hfit : base.toUInt64.toNat + closeTblImg.text.size < 2 ^ 64) :
    x64Target.TablesOk (closeTblImg.hostOf base) [arithTbl] :=
  x64_tablesOk_of_codeImage (closeTblImg.loaded base hfit).2 rfl rfl closeTbl_strides_pinned_ok

private theorem callTblImg_fnSpecs (base : Int64)
    (hfit : base.toUInt64.toNat + callTblImg.text.size < 2 ^ 64) :
    x64Target.FnSpec (callTblImg.hostOf base) "dispatch"
      (Func.spec arithEnv dispatchI32Flat.toFn.body)
      (Rega.effFrame x64Target.toIsa dispatchHints arithExt [arithTbl] + 8) 0 ∧
    x64Target.FnSpec (callTblImg.hostOf base) "dispatch_live"
      (Func.spec arithEnv dispatchLiveFlat.toFn.body)
      (Rega.effFrame x64Target.toIsa dispatchLiveHints arithExt [arithTbl] + 8) 0 :=
  callTblProg_fnSpecs (callTblImg.hostOf base) rfl (callTblImg.loaded base hfit).2.labels_unique
    (callTblImg_tablesOk base hfit)

run_meta do
  let lm ← match lowerDirectives closeTblGlobals closeTblProg false true with
    | .ok m => pure m
    | .error e => throwError "lowerDirectives failed: {e}"
  let imgBytes := (CodeImage.ofNat .x86_64 closeTblImg.textNat closeTblImg.entries).text
  unless imgBytes == lm.bytes do
    throwError "closeTblImg bytes ({imgBytes.size}B) != ElfLower bytes ({lm.bytes.size}B)"

private theorem callTblImg_trampoline_xed_decode :
    let sz := callTblImg.text.size
    (((decodeXed? (callTblImg.text.extract (sz - 16) sz)).bind decodeToKraken).map (·.len),
     ((decodeXed? (callTblImg.text.extract (sz - 11) sz)).bind decodeToKraken).map (·.len),
     ((decodeXed? (callTblImg.text.extract (sz - 8) sz)).bind decodeToKraken).map (·.len),
     ((decodeXed? (callTblImg.text.extract (sz - 3) sz)).bind decodeToKraken).map (·.len)) =
      (some 5, some 3, some 5, some 3) := by
  dsimp only; t_kernel_rfl

/-! ## 5. `<= std3` Axiom Audits -/

#assert_std3 LeanQbe.T.Amd64.x64CallTable_spec
#assert_std3 LeanQbe.T.Amd64.x64_postPair_lowerFn_tables_correct
#assert_std3 LeanQbe.T.Amd64.x64_tablesOk_of_uniformLayout
#assert_std3 LeanQbe.T.Amd64.AsmV2.lowerDirectives_closed_sound_pinned
#assert_std3 LeanQbe.T.Amd64.AsmV2.lowerDirectives_closed_sound_aligned_pinned
#assert_std3 LeanQbe.T.Amd64.AsmV2.NativeBridge.x64_tablesOk_of_codeImage
#assert_std3 LeanQbe.T.Amd64.AsmV2.NativeBridge.x64_tablesOk_of_pinned_v2Layout
#assert_std3 x64Frame_table_config
#assert_std3 callTblProg_abiClean
#assert_std3 callTblProg_noBareRel
#assert_std3 callTblProg_uniform_fnSpecs
#assert_std3 closeTblProg_elfLower_tablesOk
#assert_std3 closeTblProg_elfLower_aligned_pinned
#assert_std3 closeTbl_strides_corrupted_reject
#assert_std3 callTblImg_tablesOk
#assert_std3 closeTblImg_tablesOk
#assert_std3 callTblImg_fnSpecs
#assert_std3 dispatch_spec_tag0_tag1
#assert_std3 callTblImg_trampoline_xed_decode

end LeanQbeTest.T.CallTableX64Test
