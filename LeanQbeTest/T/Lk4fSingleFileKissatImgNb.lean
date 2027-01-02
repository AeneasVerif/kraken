/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
public import LeanQbeTest.T.Lk4fSingleFileRoSpec
public import LeanQbeTest.T.Lk4fSingleFileX64AdPlan
import LeanQbe.T.Spill
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk4fSingleFileX64AdPlan
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Certified `16`-Fn `lkSfNativeBinMod` Compilation & `.data.rel.ro` Descriptor
(`Lk4fSingleFileKissatImgNb`)

Arch-isolated (`0` Arm64 imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`), slim import closure:
compiles the `16`-fn `lkSfNativeBinMod` (`indBudget := 4096`, `maxBound ≤ 8192`) into
`kissatNbCode` + `kissatNbCert` with the exact `.data.rel.ro` dispatch table `kissatTableRoDefs`
and `33`-symbol export list `kissatRoExports` matching `Lk4fSingleFileNativeBinX64Emit`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatImgNb

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileX64AdPlan

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatImgNb"

@[expose] public def kissatNbX64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] [] 4096

@[expose] public def kissatNbX64BoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfAccHook_fns.map Fn.name).contains nm then 1536
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 7168
  else 7424

@[expose] public def kissatNbX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy x64LegalTarget lkSfNativeBinExterns kissatNbX64BoundOf)

private def kissatNbX64Hints : List lkSfAdX64Isa.Hints :=
  by_elab
    let hs := lkSfNativeBin_fns.map fun f => Spill.hints lkSfAdX64Isa f []
    return Lean.toExpr hs

-- Emit exposed `kissatNbCode` and `kissatNbBounds` as pure directive/bound literals.
run_cmd do
  let ns ← Lean.getCurrNamespace
  let hs := lkSfNativeBin_fns.map fun f => Spill.hints lkSfAdX64Isa f []
  let ext0 := mkSfExtBoundsBy x64LegalTarget lkSfNativeBinExterns kissatNbX64BoundOf
  match compileModuleGenDirectAux kissatNbX64Ctx lkSfAdX64Isa lkSfAdX64Isa.frame.raBytes
      ext0 [] 0 lkSfNativeBin_fns hs with
  | .error e => throwError "kissatNbCode compile failed: {e}"
  | .ok (code, bnds) =>
    let progTy := Lean.mkConst ``Kraken.X64.Program
    let bndPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero])
      (Lean.mkConst ``Sym) (Lean.mkConst ``Nat)
    let bndsTy := Lean.mkApp (Lean.mkConst ``List [.zero]) bndPairTy
    Lean.Elab.Command.liftCoreM do
      let dCode := Lean.Declaration.defnDecl {
        name := ns ++ `kissatNbCode, levelParams := [], type := progTy,
        value := Lean.toExpr code, hints := .regular 0, safety := .safe }
      Lean.addDecl dCode (forceExpose := true)
      Lean.compileDecl dCode
      let dBnds := Lean.Declaration.defnDecl {
        name := ns ++ `kissatNbBounds, levelParams := [], type := bndsTy,
        value := Lean.toExpr bnds, hints := .regular 0, safety := .safe }
      Lean.addDecl dBnds (forceExpose := true)
      Lean.compileDecl dBnds

private theorem kissatNb_direct_eq :
    compileModuleGenDirectAux kissatNbX64Ctx lkSfAdX64Targ.toIsa lkSfAdX64Targ.frame.raBytes
      kissatNbX64Ext0 [] 0 lkSfNativeBinMod.fns kissatNbX64Hints =
      .ok (kissatNbCode, kissatNbBounds) := by
  t_kernel_rfl

public theorem kissatNb_bounds_le_8192 : ∀ p ∈ kissatNbBounds, p.2 ≤ 8192 := by
  have hchk : kissatNbBounds.all (fun p => Nat.ble p.2 8192) = true := by t_kernel_rfl
  intro p hp
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)

/-- Certified `DirectCertGen` for all `16` functions of `lkSfNativeBinMod` (`indBudget := 4096`,
`maxBound := 8192`). -/
public def kissatNbCert :
    DirectCertGen lkSfAdX64Targ kissatNbX64Ctx lkSfNativeBinMod kissatNbX64Ext0 [] 0 8192 :=
  DirectCertGen.ofSingle kissatNbX64Hints kissatNbCode kissatNbBounds
    kissatNb_direct_eq kissatNb_bounds_le_8192

public theorem kissatNbCert_code_eq : kissatNbCert.code = kissatNbCode :=
  List.append_nil _

/-- Exact `.data.rel.ro` dispatch table descriptor for `bv_solve_bytes_buf` (`2` relocs). -/
@[expose] public def kissatBvSolveEntry : NativeBinTableEntry :=
  { roNameSym := "lk_sf_nb_trig_bv_solve"
    triggerName := "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf"
    fnSym := "bv_solve_bytes_buf"
    maxWorkCap := 262144
    outLen := 0 }

@[expose] public def kissatTableRoDefs : List RodataDef :=
  mkNativeBinRodataDefs "lk_sf_native_bin_table" [kissatBvSolveEntry]

/-- Complete `33`-symbol export table (`31` `lkSfRoExports` + `"lk_sf_native_bin_cb"` +
`"bv_solve_bytes_buf"`). -/
@[expose] public def kissatRoExports : List Sym :=
  lkSfRoExports ++ ["lk_sf_native_bin_cb", "bv_solve_bytes_buf"]

#assert_std3 kissatNb_direct_eq
#assert_std3 kissatNb_bounds_le_8192
#assert_std3 kissatNbCert_code_eq

end LeanQbeTest.T.Lk4fSingleFileKissatImgNb
