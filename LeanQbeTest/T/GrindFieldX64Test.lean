/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.GrindCheckers.Field.Proc
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.MainCertSeg
import LeanQbe.T.MainHints
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# SysV x86-64 Compilation, `Realization byteSem` & Machine Soundness (`GrindFieldX64Test`)

Compiles the 27-function `fieldUnit` (`fieldModule`) to SysV x86-64 machine code (`<= std3`,
`0` Arm64 imports):
1. Exposes computable `fieldX64Hints`, `fieldX64Code`, and `buildFieldX64Image : Except String
   CodeImage` for `LeanQbeNative` W^X JIT execution (`Code.load .x86_64 img.text`).
2. Builds `fieldUnitCert : LinkedCert ... fieldModule` and `fieldUnitReal : Realization byteSem
   fieldUnit` via `compileChecked` + `SegChunks.ofCompiled` + `LinkedCert.ofSegs` + `realizeLinked`.
3. Proves end-to-end x86-64 machine-code soundness `fieldX64_rat_eq_end_to_end` and
   `fieldX64_polyq_eq_end_to_end` over generic `[Lean.Grind.Field α] [Lean.Grind.IsCharP α 0]`.
4. Verifies via `#guard_msgs in #print axioms` that the entire x86-64 machine-code chain depends
   only on `[propext, Classical.choice, Quot.sound]` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.GrindFieldX64Test

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Examples.GrindCheckers.Field.Wire
open LeanQbe.T.Examples.GrindCheckers.Field.Spec

/-! ## 1. Computable x86-64 Compilation & `CodeImage` Assembly (`LeanQbeNative` JIT Input) -/

def fieldExports : List Sym := ["field_rat_eq_bytes"]

/-- Register-allocation hints for all `27` functions of `fieldModule` on SysV x86-64. -/
def fieldX64Hints : List x64Target.toIsa.Hints :=
  fieldModule.fns.map (Fn.computeHints x64Target.toIsa x64LegalTarget)

/-- Computable SysV x86-64 directive stream for `fieldModule`. -/
def fieldX64Code : _root_.Program :=
  extractCode (compileModule x64Target.toIsa x64LegalTarget x64Target.frame.raBytes
    [] [] 0 fieldModule.fns fieldX64Hints)

/-- Computable x86-64 `CodeImage` for `fieldModule` (`Code.load .x86_64 img.text`). -/
def buildFieldX64Image : Except String CodeImage :=
  assembleX64CodeImage .allRel32 fieldExports fieldX64Code

/-! ## 2. `LinkedCert`, `Realization byteSem fieldUnit` & Machine-Code Soundness (`<= std3`) -/

/-- Verified 1-chunk `SegChunks` for `fieldModule` from `checkCompile = true`. -/
noncomputable def fieldSegChunks (hints : List x64Target.toIsa.Hints)
    (hchk : checkCompile x64Target x64Layout x64LegalTarget [] [] 0
      fieldModule.fns hints 2048 = true) :
    SegChunks x64Target x64LegalTarget [] 0 2048 :=
  SegChunks.ofCompiled
    (compileChecked x64Target x64Layout x64LegalTarget x64LabelClean [] [] 0
      fieldModule.fns hints 2048 hchk)

/-- Verified `LinkedCert` for `fieldModule` on SysV x86-64. -/
noncomputable def fieldUnitCert (hints : List x64Target.toIsa.Hints)
    (hchk : checkCompile x64Target x64Layout x64LegalTarget [] [] 0
      fieldModule.fns hints 2048 = true)
    (hlink : checkLinkList x64Layout []
      (SegChunks.allChunks [fieldSegChunks hints hchk]) = true) :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean fieldModule :=
  LinkedCert.ofSegs [fieldSegChunks hints hchk] (List.append_nil _).symm hlink

theorem fieldUnitCert_code_eq (hints : List x64Target.toIsa.Hints)
    (hchk : checkCompile x64Target x64Layout x64LegalTarget [] [] 0
      fieldModule.fns hints 2048 = true)
    (hlink : checkLinkList x64Layout []
      (SegChunks.allChunks [fieldSegChunks hints hchk]) = true) :
    (fieldUnitCert hints hchk hlink).code =
      extractCode (compileModule x64Target.toIsa x64LegalTarget x64Target.frame.raBytes
        [] [] 0 fieldModule.fns hints) := by
  dsimp only [fieldUnitCert, LinkedCert.ofSegs, LinkedCert.code, chunksCode,
    SegChunks.allChunks, fieldSegChunks, SegChunks.ofCompiled, compileChecked]
  exact List.append_nil _

/-- Verified host-free x86-64 `Realization byteSem fieldUnit`. -/
noncomputable def fieldUnitReal (hints : List x64Target.toIsa.Hints)
    (hchk : checkCompile x64Target x64Layout x64LegalTarget [] [] 0
      fieldModule.fns hints 2048 = true)
    (hlink : checkLinkList x64Layout []
      (SegChunks.allChunks [fieldSegChunks hints hchk]) = true)
    (img : CodeImage)
    (hbuild : assembleX64CodeImage .allRel32 fieldExports
      (fieldUnitCert hints hchk hlink).code = .ok img)
    (habi : abiClean (fieldUnitCert hints hchk hlink).code = true)
    (hnoRel : noBareRelLabelProg (fieldUnitCert hints hchk hlink).code = true) :
    Realization byteSem fieldUnit :=
  realizeLinked fieldUnit (fieldUnitCert hints hchk hlink) (by decide) img fieldExports
    (ImageOk.of_build hbuild) _ (hostsImage_of_build _ _ _ _ hbuild)
    habi (noBareRelLabel_of_build _ _ _ _ hbuild hnoRel)

/-- End-to-end x86-64 machine-code Mode-0 RPN soundness over `[Field α] [IsCharP α 0]`. -/
theorem fieldX64_rat_eq_end_to_end (hints : List x64Target.toIsa.Hints)
    (hchk : checkCompile x64Target x64Layout x64LegalTarget [] [] 0
      fieldModule.fns hints 2048 = true)
    (hlink : checkLinkList x64Layout []
      (SegChunks.allChunks [fieldSegChunks hints hchk]) = true)
    (img : CodeImage)
    (hbuild : assembleX64CodeImage .allRel32 fieldExports
      (fieldUnitCert hints hchk hlink).code = .ok img)
    (habi : abiClean (fieldUnitCert hints hchk hlink).code = true)
    (hnoRel : noBareRelLabelProg (fieldUnitCert hints hchk hlink).code = true)
    {workBytes : Nat} {prob cert : SizedBytes}
    (hval : prob.Valid) (hmag : fratMagicWord prob.n = fratMagicRpn)
    (hdom : (fieldDom workBytes) (sizedInputs #[prob, cert]) = true)
    (hret : img.Returns byteSem "field_rat_eq_bytes" (fieldAbi workBytes)
      (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] :
    denoteRpnLhsK (α := α) prob.n = denoteRpnRhsK (α := α) prob.n := by
  have hprocRet : (fieldProc workBytes).Returns (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩ :=
    (fieldUnitReal hints hchk hlink img hbuild habi hnoRel).returns
      (P := fieldProc workBytes) List.mem_cons_self hdom hret
  exact field_rat_eq_sound hval hmag (NativeProc.post_of_returns hprocRet)

/-- End-to-end x86-64 machine-code Mode-1 `PolyQ` soundness over `[Field α] [IsCharP α 0]`. -/
theorem fieldX64_polyq_eq_end_to_end (hints : List x64Target.toIsa.Hints)
    (hchk : checkCompile x64Target x64Layout x64LegalTarget [] [] 0
      fieldModule.fns hints 2048 = true)
    (hlink : checkLinkList x64Layout []
      (SegChunks.allChunks [fieldSegChunks hints hchk]) = true)
    (img : CodeImage)
    (hbuild : assembleX64CodeImage .allRel32 fieldExports
      (fieldUnitCert hints hchk hlink).code = .ok img)
    (habi : abiClean (fieldUnitCert hints hchk hlink).code = true)
    (hnoRel : noBareRelLabelProg (fieldUnitCert hints hchk hlink).code = true)
    {workBytes : Nat} {prob cert : SizedBytes}
    (hval : prob.Valid) (hmag : fratMagicWord prob.n = fratMagicPolyQ)
    (hdom : (fieldDom workBytes) (sizedInputs #[prob, cert]) = true)
    (hret : img.Returns byteSem "field_rat_eq_bytes" (fieldAbi workBytes)
      (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0]
    (ctx : Lean.Grind.CommRing.Context α) :
    denotePolyQLhsK ctx prob.n = denotePolyQRhsK ctx prob.len prob.n := by
  have hprocRet : (fieldProc workBytes).Returns (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩ :=
    (fieldUnitReal hints hchk hlink img hbuild habi hnoRel).returns
      (P := fieldProc workBytes) List.mem_cons_self hdom hret
  exact field_polyq_eq_sound hval hmag (NativeProc.post_of_returns hprocRet) ctx

/-! ## 3. `<= std3` Axiom Audits -/

open Lean Meta LeanQbe.T.Native.Std3Guard in
run_meta do
  for thm in [``fieldX64Hints, ``fieldX64Code, ``buildFieldX64Image, ``fieldSegChunks,
      ``fieldUnitCert, ``fieldUnitCert_code_eq, ``fieldUnitReal,
      ``fieldX64_rat_eq_end_to_end, ``fieldX64_polyq_eq_end_to_end] do
    for ax in ← collectAxioms thm do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom outside std3: {ax}"

end LeanQbeTest.T.GrindFieldX64Test
