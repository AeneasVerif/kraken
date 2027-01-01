/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.ByteSemRo
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
public import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
public import LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
public import LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
public import LeanQbeTest.T.Lk4fSingleFileKissatImgNb
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# `98`-Chunk Partition & All-6-Conjuncts Spec of `1,398`-Fn Kissat `RoCodeImage`
(`Lk4fSingleFileKissatImg1398Chunks`)

Arch-isolated (`0` Arm64 imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`):
- `kissat1398Code`: complete `1,398`-fn x86-64 directive stream statically linking SingleFile
  (`899` fns) + `lkSfNativeBinMod` (`16` fns) + `NativeBvSolve.bvSolveNativeCert.code` (`483` fns).
- `kissat1398Chunks`: exact `98`-chunk partition (`43` SingleFile + `1` NativeBinCb + `54`
  Kissat/Bitblast) with polymorphic zero-unfolding proof `kissat1398Code_eq_chunks_flatten`.
- `Kissat1398RoBuilt`: exact all-6-conjuncts build witness matching `lkSfNbX64Built` verbatim.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatImg1398Chunks

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples
open LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileX64Emit
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
open LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
open LeanQbeTest.T.Lk4fSingleFileKissatImgNb

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatImg1398Chunks"

public section

/-- Complete `1,398`-fn x86-64 directive stream (`899` SingleFile + `16` NativeBinCb + `483`
`bvSolveNativeCert.code`). -/
@[expose] noncomputable def kissat1398Code : Kraken.X64.Program :=
  lkSfX64AllCode ++ kissatNbCode ++ NativeBvSolve.bvSolveNativeCert.code

/-- `54`-chunk Kissat/Bitblast tail matching `NativeBvSolve.bvSolveCode_eq_flatten`. -/
@[expose] noncomputable def kissatBvSolveChunks : List Kraken.X64.Program :=
  [ NativeCec.ds0, NativeCec.ds1, NativeCec.ds2, NativeCec.ds3, NativeCec.ds4, NativeCec.ds5
  , NativeCec.ds6, NativeCec.ds7, NativeCec.ds8, NativeCec.ds9, NativeCec.ds10, NativeCec.ds11
  , NativeCec.ds12, NativeCec.ds13, NativeCec.ds14, NativeCec.ds15, NativeCec.ds16
  , NativeCec.ds17, NativeCec.ds18, NativeCec.ds19, NativeCec.ds20, NativeCec.ds21
  , NativeCec.ds22, NativeCec.ds23, NativeCec.ds24, NativeCec.ds25, NativeCec.ds26
  , NativeCec.ds27, NativeCec.ds28, NativeCec.ds29, NativeCec.ds30, NativeCec.ds31
  , NativeCec.ds32, NativeCec.ds33, NativeCec.ds34, NativeCec.ds35, NativeCec.ds36
  , NativeCec.ds37, NativeCec.ds38, NativeCec.ds39, NativeCec.ds40, NativeCec.ds41
  , NativeCec.ds42, NativeCec.ds43, NativeCec.ds44, NativeCec.ds45, NativeCec.ds46
  , NativeCec.ds47, NativeCec.ds48, NativeCec.ds49, NativeCec.ds50, NativeCec.ds51
  , NativeBvSolve.ds52, NativeBvSolve.ds53 ]

/-- Exact `98`-chunk partition of `kissat1398Code` (`43` SingleFile + `1` NativeBinCb + `54`
Kissat/Bitblast). -/
@[expose] noncomputable def kissat1398Chunks : List Kraken.X64.Program :=
  lkSfX64Chunks ++ [kissatNbCode] ++ kissatBvSolveChunks

private theorem flatten3_parts {α : Type} {a b c : List α} {ca cc : List (List α)}
    (ha : a = ca.flatten) (hc : c = cc.flatten) :
    a ++ b ++ c = (ca ++ [b] ++ cc).flatten := by
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [ha, hc]

theorem kissat1398Code_eq_chunks_flatten : kissat1398Code = kissat1398Chunks.flatten :=
  flatten3_parts lkSfX64AllCode_eq_chunks_flatten NativeBvSolve.bvSolveCode_eq_flatten

/-- Exact all-6-conjuncts `RoCodeImage` build predicate matching
`Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built` on the real `1,398`-fn Kissat x86-64 image with
relocated `.data.rel.ro` dispatch table (`kissatTableRoDefs`). -/
@[expose] def Kissat1398RoBuilt (img : RoCodeImage) : Prop :=
  assembleX64RoCodeImage {} kissatRoExports kissat1398Code kissatTableRoDefs = .ok img ∧
  img.toCodeImage.checkValid kissatRoExports = .ok img.toCodeImage ∧
  img.nxValid kissatRoExports = true ∧
  checkRoImgConformsAt img kissatTableRoDefs = true ∧
  checkSfCbOffsetsPos img = true ∧
  checkCodeOffsetsPosGen img ["lk_sf_native_bin_cb", "bv_solve_bytes_buf"] = true

#assert_std3 kissat1398Code_eq_chunks_flatten

end

end LeanQbeTest.T.Lk4fSingleFileKissatImg1398Chunks
