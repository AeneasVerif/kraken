/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectFlat
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSegApi
import LeanQbeTest.T.GrindDirectLinarith.CertG0
import LeanQbeTest.T.GrindDirectLinarith.CertG1
import LeanQbeTest.T.GrindDirectLinarith.CertG2
import LeanQbeTest.T.GrindDirectLinarith.CertG3
import LeanQbeTest.T.GrindDirectLinarith.CertG4
import LeanQbeTest.T.GrindDirectLinarith.CertG5
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Closed x86-64 Realization for `LFK1-Direct` (`LeanQbeTest.T.GrindDirectLinarith.Real`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` sorry, `0` unsafe:
1. `lfkDirectCert`: verified x86-64 `LinkedCert` compiling the 114-function self-contained
   `lfkDirectFlat.mod` (`96` Wasm-SFI Dual-Simplex fns + `17` verified `LFK1`/`LcnfC0BigNum` fns
   + `1` `GrindWasmHost` TOCTOU wrapper, `0` externs).
2. `lfkDirectImg`: kernel-validated `Nat`-literal x86-64 image (`x64_native_image`).
3. `lfkDirectReal : Realization byteSem lfkDirectFlatUnit`: closed `@[native_realization]`
   exporting `["lfk_direct_check_bytes"]`, plus `lfk_direct_x64_spec` and `lfk_direct_x64_sound`
   bridging directly to `Init.Grind.Ordered.Linarith` (`hypsHoldK ctx prob.n → False`).
-/

set_option autoImplicit false
set_option maxRecDepth 65536

namespace LeanQbeTest.T.GrindDirectLinarith.Real

open Lean.Grind Lean.Grind.Linarith
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.GrindCheckers.WasmHost
open LeanQbe.T.Examples.GrindCheckers.LinarithDirect
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

private noncomputable def lfkDirectGroups :
    List (CheckedSegGroup x64Target x64LegalTarget [] 0 2048) :=
  [ LeanQbeTest.T.GrindDirectLinarith.CertG0.grp00,
    LeanQbeTest.T.GrindDirectLinarith.CertG0.grp01,
    LeanQbeTest.T.GrindDirectLinarith.CertG0.grp02,
    LeanQbeTest.T.GrindDirectLinarith.CertG0.grp03,
    LeanQbeTest.T.GrindDirectLinarith.CertG1.grp04,
    LeanQbeTest.T.GrindDirectLinarith.CertG1.grp05,
    LeanQbeTest.T.GrindDirectLinarith.CertG1.grp06,
    LeanQbeTest.T.GrindDirectLinarith.CertG1.grp07,
    LeanQbeTest.T.GrindDirectLinarith.CertG2.grp08,
    LeanQbeTest.T.GrindDirectLinarith.CertG2.grp09,
    LeanQbeTest.T.GrindDirectLinarith.CertG2.grp10,
    LeanQbeTest.T.GrindDirectLinarith.CertG2.grp11,
    LeanQbeTest.T.GrindDirectLinarith.CertG3.grp12,
    LeanQbeTest.T.GrindDirectLinarith.CertG3.grp13,
    LeanQbeTest.T.GrindDirectLinarith.CertG3.grp14,
    LeanQbeTest.T.GrindDirectLinarith.CertG3.grp15,
    LeanQbeTest.T.GrindDirectLinarith.CertG4.grp16,
    LeanQbeTest.T.GrindDirectLinarith.CertG4.grp17,
    LeanQbeTest.T.GrindDirectLinarith.CertG4.grp18,
    LeanQbeTest.T.GrindDirectLinarith.CertG4.grp19,
    LeanQbeTest.T.GrindDirectLinarith.CertG5.grp20,
    LeanQbeTest.T.GrindDirectLinarith.CertG5.grp21,
    LeanQbeTest.T.GrindDirectLinarith.CertG5.grp22,
    LeanQbeTest.T.GrindDirectLinarith.CertG5.grp23,
    LeanQbeTest.T.GrindDirectLinarith.CertG5.grp24 ]

private theorem lfkDirect_fns_eq :
    lfkDirectFlat.mod.fns = SegChunks.allFns (lfkDirectGroups.map (·.seg)) := by
  rfl

private theorem lfkDirect_chain :
    CheckedSegGroup.chainedFrom [] lfkDirectGroups := by
  repeat constructor

private theorem lfkDirect_meta :
    checkLinkMeta x64Layout (SegChunks.allChunks (lfkDirectGroups.map (·.seg))) = true := by
  t_kernel_rfl

private noncomputable def lfkDirectCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      lfkDirectFlat.mod [] [] 0 2048 :=
  LinkedCert.ofCheckedSegGroups lfkDirectGroups lfkDirect_fns_eq lfkDirect_chain lfkDirect_meta

private noncomputable def segs0 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ LeanQbeTest.T.GrindDirectLinarith.CertG0.seg00,
    LeanQbeTest.T.GrindDirectLinarith.CertG0.seg01,
    LeanQbeTest.T.GrindDirectLinarith.CertG0.seg02,
    LeanQbeTest.T.GrindDirectLinarith.CertG0.seg03 ]

private noncomputable def segs1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ LeanQbeTest.T.GrindDirectLinarith.CertG1.seg04,
    LeanQbeTest.T.GrindDirectLinarith.CertG1.seg05,
    LeanQbeTest.T.GrindDirectLinarith.CertG1.seg06,
    LeanQbeTest.T.GrindDirectLinarith.CertG1.seg07 ]

private noncomputable def segs2 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ LeanQbeTest.T.GrindDirectLinarith.CertG2.seg08,
    LeanQbeTest.T.GrindDirectLinarith.CertG2.seg09,
    LeanQbeTest.T.GrindDirectLinarith.CertG2.seg10,
    LeanQbeTest.T.GrindDirectLinarith.CertG2.seg11 ]

private noncomputable def segs3 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ LeanQbeTest.T.GrindDirectLinarith.CertG3.seg12,
    LeanQbeTest.T.GrindDirectLinarith.CertG3.seg13,
    LeanQbeTest.T.GrindDirectLinarith.CertG3.seg14,
    LeanQbeTest.T.GrindDirectLinarith.CertG3.seg15 ]

private noncomputable def segs4 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ LeanQbeTest.T.GrindDirectLinarith.CertG4.seg16,
    LeanQbeTest.T.GrindDirectLinarith.CertG4.seg17,
    LeanQbeTest.T.GrindDirectLinarith.CertG4.seg18,
    LeanQbeTest.T.GrindDirectLinarith.CertG4.seg19 ]

private noncomputable def segs5 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ LeanQbeTest.T.GrindDirectLinarith.CertG5.seg20,
    LeanQbeTest.T.GrindDirectLinarith.CertG5.seg21,
    LeanQbeTest.T.GrindDirectLinarith.CertG5.seg22,
    LeanQbeTest.T.GrindDirectLinarith.CertG5.seg23,
    LeanQbeTest.T.GrindDirectLinarith.CertG5.seg24 ]

private noncomputable def ds0 : Kraken.X64.Program := chunksCode (SegChunks.allChunks segs0)
private noncomputable def ds1 : Kraken.X64.Program := chunksCode (SegChunks.allChunks segs1)
private noncomputable def ds2 : Kraken.X64.Program := chunksCode (SegChunks.allChunks segs2)
private noncomputable def ds3 : Kraken.X64.Program := chunksCode (SegChunks.allChunks segs3)
private noncomputable def ds4 : Kraken.X64.Program := chunksCode (SegChunks.allChunks segs4)
private noncomputable def ds5 : Kraken.X64.Program := chunksCode (SegChunks.allChunks segs5)

private theorem lfkDirectSegs_eq :
    lfkDirectGroups.map (·.seg) = segs0 ++ (segs1 ++ (segs2 ++ (segs3 ++ (segs4 ++ segs5)))) := rfl

private theorem lfkDirectCode_eq_flatten :
    lfkDirectCert.code = [ds0, ds1, ds2, ds3, ds4, ds5].flatten := by
  change chunksCode (SegChunks.allChunks (lfkDirectGroups.map (·.seg))) =
    ds0 ++ (ds1 ++ (ds2 ++ (ds3 ++ (ds4 ++ (ds5 ++ [])))))
  rw [lfkDirectSegs_eq]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    ds0, ds1, ds2, ds3, ds4, ds5, List.append_nil]

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_sketch_shard sk0 := ds0
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_sketch_shard sk1 := ds1
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_sketch_shard sk2 := ds2
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_sketch_shard sk3 := ds3
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_sketch_shard sk4 := ds4
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_sketch_shard sk5 := ds5

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_img_meta lfkDirectMeta := [sk0, sk1, sk2, sk3, sk4, sk5]
  exports ["lfk_direct_check_bytes"] (sortSlices := 6)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_encode_shard enc0 := ds0 from lfkDirectMeta at 0
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_encode_shard enc1 := ds1 from lfkDirectMeta at 1
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_encode_shard enc2 := ds2 from lfkDirectMeta at 2
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_encode_shard enc3 := ds3 from lfkDirectMeta at 3
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_encode_shard enc4 := ds4 from lfkDirectMeta at 4
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_encode_shard enc5 := ds5 from lfkDirectMeta at 5

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_img_lit lfkDirectImg := lfkDirectMeta
  with [enc0.rawNat, enc1.rawNat, enc2.rawNat, enc3.rawNat, enc4.rawNat, enc5.rawNat]
  exports ["lfk_direct_check_bytes"]

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_check_shard chk0 := ds0 with enc0 on lfkDirectImg using lfkDirectMeta at 0
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_check_shard chk1 := ds1 with enc1 on lfkDirectImg using lfkDirectMeta at 1
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_check_shard chk2 := ds2 with enc2 on lfkDirectImg using lfkDirectMeta at 2
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_check_shard chk3 := ds3 with enc3 on lfkDirectImg using lfkDirectMeta at 3
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_check_shard chk4 := ds4 with enc4 on lfkDirectImg using lfkDirectMeta at 4
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_check_shard chk5 := ds5 with enc5 on lfkDirectImg using lfkDirectMeta at 5

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image lfkDirectImg := lfkDirectCert.code
  from [ds0, ds1, ds2, ds3, ds4, ds5]
  with [chk0, chk1, chk2, chk3, chk4, chk5]
  using lfkDirectMeta
  proof lfkDirectCode_eq_flatten

private theorem abiClean_ds0 : abiClean ds0 = true := by t_kernel_rfl
private theorem abiClean_ds1 : abiClean ds1 = true := by t_kernel_rfl
private theorem abiClean_ds2 : abiClean ds2 = true := by t_kernel_rfl
private theorem abiClean_ds3 : abiClean ds3 = true := by t_kernel_rfl
private theorem abiClean_ds4 : abiClean ds4 = true := by t_kernel_rfl
private theorem abiClean_ds5 : abiClean ds5 = true := by t_kernel_rfl

private theorem lfkDirect_abiClean : abiClean lfkDirectCert.code = true := by
  rw [lfkDirectCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_ds0, abiClean_ds1, abiClean_ds2, abiClean_ds3, abiClean_ds4, abiClean_ds5,
    Bool.and_self]

private theorem noBareRel_ds0 : noBareRelLabelProg ds0 = true := by t_kernel_rfl
private theorem noBareRel_ds1 : noBareRelLabelProg ds1 = true := by t_kernel_rfl
private theorem noBareRel_ds2 : noBareRelLabelProg ds2 = true := by t_kernel_rfl
private theorem noBareRel_ds3 : noBareRelLabelProg ds3 = true := by t_kernel_rfl
private theorem noBareRel_ds4 : noBareRelLabelProg ds4 = true := by t_kernel_rfl
private theorem noBareRel_ds5 : noBareRelLabelProg ds5 = true := by t_kernel_rfl

private theorem lfkDirect_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + lfkDirectImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (lfkDirectImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg lfkDirectCert.code = true
  rw [lfkDirectCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    noBareRel_ds0, noBareRel_ds1, noBareRel_ds2, noBareRel_ds3, noBareRel_ds4, noBareRel_ds5,
    Bool.and_self]

private noncomputable def lfkDirectRealRaw : Realization byteSem lfkDirectFlatUnit :=
  realizeLinked lfkDirectFlatUnit lfkDirectCert (by decide)
    lfkDirectImg ["lfk_direct_check_bytes"] (ImageOk.of_checkValidNat lfkDirectImg.valid)
    lfkDirectImg.hostOf lfkDirectImg.loaded lfkDirect_abiClean lfkDirect_noBareRelLabel

public theorem lfkDirectReal_lift :
    ∀ {fn abi dom post}, fn ∈ (["lfk_direct_check_bytes"] : List Sym) →
      QbeCallSpec lfkDirectFlatUnit fn abi dom post →
      lfkDirectImg.Spec byteSem dom fn abi post :=
  lfkDirectRealRaw.lift

/-- Closed host-free x86-64 realization of `lfkDirectFlatUnit` (`0` build hypotheses, `<= std3`). -/
@[expose, native_realization] public def lfkDirectReal : Realization byteSem lfkDirectFlatUnit :=
  Realization.mk lfkDirectImg ["lfk_direct_check_bytes"] lfkDirectReal_lift

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `lfk_direct_check_bytes`. -/
public theorem lfk_direct_x64_spec (workLen : Nat) :
    lfkDirectImg.Spec byteSem (grindWasmDom workLen) "lfk_direct_check_bytes"
      (grindWasmAbi workLen) lfkDirectPost :=
  lfkDirectReal.lift List.mem_cons_self (lfkDirectFlat_callSpec workLen)

/-- **End-to-end x86-64 `LeanQbeNative` W^X JIT soundness theorem (`<= std3`)**:
If executing the verified x86-64 image `lfkDirectImg` on `(prob, aux)` (ZERO certificate from
Lean!) returns `rc = 1#64` under `byteSem`, then `hypsHoldK ctx prob.n → False` in every
ordered `IntModule`. -/
public theorem lfk_direct_x64_sound {workLen : Nat} {prob aux : SizedBytes}
    {outs : NativeOutputs}
    (hdom : grindWasmDom workLen (sizedInputs #[prob, aux]) = true)
    (hret : lfkDirectImg.Returns byteSem "lfk_direct_check_bytes" (grindWasmAbi workLen)
      (sizedInputs #[prob, aux]) ⟨1#64, outs⟩)
    {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    (ctx : Context α)
    (hhyps : hypsHoldK ctx prob.n) : False := by
  have hpost := CodeImage.post_of_returns (lfk_direct_x64_spec workLen) hdom hret
  exact lfk_direct_unsat_sound hpost rfl ctx hhyps

/-- Exported verified x86-64 machine-code bytes for the W^X JIT benchmark harness. -/
public def lfkDirectX64Text : ByteArray := lfkDirectImg.text

/-- Exported verified entry-point byte offset for `"lfk_direct_check_bytes"`. -/
public def lfkDirectX64Entry? : Option Nat := lfkDirectImg.entry? "lfk_direct_check_bytes"


#assert_std3 lfkDirect_fns_eq
#assert_std3 lfkDirect_chain
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``lfkDirect_meta, ``lfkDirectSegs_eq, ``lfkDirectCode_eq_flatten, ``abiClean_ds0,
  ``abiClean_ds1, ``abiClean_ds2, ``abiClean_ds3, ``abiClean_ds4, ``abiClean_ds5,
  ``lfkDirect_abiClean, ``noBareRel_ds0, ``noBareRel_ds1, ``noBareRel_ds2, ``noBareRel_ds3,
  ``noBareRel_ds4, ``noBareRel_ds5, ``lfkDirect_noBareRelLabel, ``lfkDirectReal_lift,
  ``lfk_direct_x64_spec, ``lfk_direct_x64_sound]

end LeanQbeTest.T.GrindDirectLinarith.Real
