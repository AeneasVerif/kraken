/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectFlat
import LeanQbe.T.Examples.GrindCheckers.Linarith.Norm
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.MainCertSeg
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.GrindDirectLinarith.CertS00
import LeanQbeTest.T.GrindDirectLinarith.CertS01
import LeanQbeTest.T.GrindDirectLinarith.CertS02
import LeanQbeTest.T.GrindDirectLinarith.CertS03
import LeanQbeTest.T.GrindDirectLinarith.CertS04
import LeanQbeTest.T.GrindDirectLinarith.CertS05
import LeanQbeTest.T.GrindDirectLinarith.CertS06
import LeanQbeTest.T.GrindDirectLinarith.CertS07
import LeanQbeTest.T.GrindDirectLinarith.CertS08
import LeanQbeTest.T.GrindDirectLinarith.CertS09
import LeanQbeTest.T.GrindDirectLinarith.CertS10
import LeanQbeTest.T.GrindDirectLinarith.CertS11
import LeanQbeTest.T.GrindDirectLinarith.CertS12
import LeanQbeTest.T.GrindDirectLinarith.CertS13
import LeanQbeTest.T.GrindDirectLinarith.CertS14
import LeanQbeTest.T.GrindDirectLinarith.CertS15
import LeanQbeTest.T.GrindDirectLinarith.CertS16
import LeanQbeTest.T.GrindDirectLinarith.CertS17
import LeanQbeTest.T.GrindDirectLinarith.CertS18
import LeanQbeTest.T.GrindDirectLinarith.CertS19
import LeanQbeTest.T.GrindDirectLinarith.CertS20
import LeanQbeTest.T.GrindDirectLinarith.CertS21
import LeanQbeTest.T.GrindDirectLinarith.CertS22
import LeanQbeTest.T.GrindDirectLinarith.CertS23
import LeanQbeTest.T.GrindDirectLinarith.CertS24
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed x86-64 Realization, `std3` Audits & Open-Term Tests for `LFK1-Direct`

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` sorry, `0` unsafe:
1. `lfkDirectCert`: verified x86-64 `LinkedCert` compiling the full 114-function self-contained
   `lfkDirectFlat.mod` (`96` Wasm-SFI Dual-Simplex fns + `17` verified `LFK1`/`LcnfC0BigNum` fns
   + `1` `GrindWasmHost` TOCTOU wrapper, `0` externs).
2. `lfkDirectImg`: kernel-validated `Nat`-literal x86-64 image (`x64_native_image`).
3. `lfkDirectReal : Realization byteSem lfkDirectUnit`: closed host-free x86-64 realization
   exporting `["lfk_direct_check_bytes"]`, plus `lfk_direct_x64_spec` and `lfk_direct_x64_sound`
   bridging directly to `Init.Grind.Ordered.Linarith` (`hypsHoldK ctx prob.n → False`).
4. `assert_std3` + `collectAxioms` guards on ALL `WasmHost`, `LinarithDirect`, `FastInterp`,
   and x86-64 `LeanQbeNative` JIT headline declarations.
5. Kernel-checked open-term refutation `test_lfk_direct_open_term` over arbitrary `[IntModule α]`
   taking ZERO certificate (`emptySB`).
-/

set_option autoImplicit false
set_option maxRecDepth 65536

namespace LeanQbeTest.T.GrindDirectLinarithTest

open Lean.Grind Lean.Grind.Linarith
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.GrindCheckers.WasmHost
open LeanQbe.T.Examples.GrindCheckers.LinarithDirect
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Closed x86-64 Realization (`lfkDirectReal`) -/

private noncomputable def lfkDirectGroups :
    List (CheckedSegGroup x64Target x64LegalTarget [] 0 2048) :=
  [ LeanQbeTest.T.GrindDirectLinarith.CertS00.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS01.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS02.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS03.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS04.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS05.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS06.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS07.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS08.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS09.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS10.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS11.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS12.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS13.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS14.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS15.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS16.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS17.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS18.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS19.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS20.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS21.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS22.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS23.grp,
    LeanQbeTest.T.GrindDirectLinarith.CertS24.grp ]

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
  [ LeanQbeTest.T.GrindDirectLinarith.CertS00.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS01.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS02.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS03.seg ]

private noncomputable def segs1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ LeanQbeTest.T.GrindDirectLinarith.CertS04.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS05.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS06.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS07.seg ]

private noncomputable def segs2 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ LeanQbeTest.T.GrindDirectLinarith.CertS08.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS09.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS10.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS11.seg ]

private noncomputable def segs3 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ LeanQbeTest.T.GrindDirectLinarith.CertS12.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS13.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS14.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS15.seg ]

private noncomputable def segs4 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ LeanQbeTest.T.GrindDirectLinarith.CertS16.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS17.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS18.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS19.seg ]

private noncomputable def segs5 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ LeanQbeTest.T.GrindDirectLinarith.CertS20.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS21.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS22.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS23.seg,
    LeanQbeTest.T.GrindDirectLinarith.CertS24.seg ]

private noncomputable def ds0 : _root_.Program := chunksCode (SegChunks.allChunks segs0)
private noncomputable def ds1 : _root_.Program := chunksCode (SegChunks.allChunks segs1)
private noncomputable def ds2 : _root_.Program := chunksCode (SegChunks.allChunks segs2)
private noncomputable def ds3 : _root_.Program := chunksCode (SegChunks.allChunks segs3)
private noncomputable def ds4 : _root_.Program := chunksCode (SegChunks.allChunks segs4)
private noncomputable def ds5 : _root_.Program := chunksCode (SegChunks.allChunks segs5)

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

theorem lfkDirect_abiClean : abiClean lfkDirectCert.code = true := by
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

theorem lfkDirect_noBareRelLabel :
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

theorem lfkDirectReal_lift :
    ∀ {fn abi dom post}, fn ∈ (["lfk_direct_check_bytes"] : List Sym) →
      QbeCallSpec lfkDirectFlatUnit fn abi dom post →
      lfkDirectImg.Spec byteSem dom fn abi post :=
  lfkDirectRealRaw.lift

/-- Closed host-free x86-64 realization of `lfkDirectFlatUnit` (`0` build hypotheses, `<= std3`). -/
@[native_realization] def lfkDirectReal : Realization byteSem lfkDirectFlatUnit :=
  Realization.mk lfkDirectImg ["lfk_direct_check_bytes"] lfkDirectReal_lift

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `lfk_direct_check_bytes`. -/
theorem lfk_direct_x64_spec (workLen : Nat) :
    lfkDirectImg.Spec byteSem (grindWasmDom workLen) "lfk_direct_check_bytes"
      (grindWasmAbi workLen) lfkDirectPost :=
  lfkDirectReal.lift List.mem_cons_self (lfkDirectFlat_callSpec workLen)

/-- **End-to-end x86-64 `LeanQbeNative` W^X JIT soundness theorem (`<= std3`)**:
If executing the verified x86-64 image `lfkDirectImg` on `(prob, aux)` (ZERO certificate from
Lean!) returns `rc = 1#64` under `byteSem`, then `hypsHoldK ctx prob.n → False` in every
ordered `IntModule`. -/
theorem lfk_direct_x64_sound {workLen : Nat} {prob aux : SizedBytes}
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

/-! ## 2. `std3` Axiom & Hygiene Guard -/

assert_std3 grind_wasm_host_wp
assert_std3 mkGrindWasmHostMod_ok
assert_std3 grindWasmLinkedMod_ok
assert_std3 grindWasm_callSpec
assert_std3 grindWasm_callSpec_canon3Buf
assert_std3 grindWasm_spec6At
assert_std3 simplexWMod_valid
assert_std3 simplexWMod_acyclic
assert_std3 lfkDirectHyps
assert_std3 lfkDirectFlatMod_ok
assert_std3 lfkDirectFlat_callSpec
assert_std3 lfk_direct_unsat_sound
assert_std3 lfkDirectReal
assert_std3 lfk_direct_x64_spec
assert_std3 lfk_direct_x64_sound

run_meta do
  for thm in [``grindWasmVerified6, ``grindWasm_fastinterp_rc_sound,
      ``lfkDirectVerified6, ``lfk_direct_fastinterp_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom outside std3: {ax}"

/-! ## 3. Kernel-Checked Open-Term Refutation (Zero Certificate!) -/

abbrev lfkCycle3Words : List (BitVec 64) :=
  [BitVec.ofNat 64 (lfkMagic + 3 * 2 ^ 32), 3#64,
   BitVec.ofNat 64 (0 + 3 * 256), 0#64, 3#64, 1#64, 18446744073709551614#64,
     2#64, 18446744073709551615#64,
   BitVec.ofNat 64 (0 + 3 * 256), 1#64, 3#64, 2#64, 18446744073709551614#64,
     0#64, 18446744073709551615#64,
   BitVec.ofNat 64 (1 + 3 * 256), 2#64, 3#64, 0#64, 18446744073709551614#64,
     1#64, 18446744073709551615#64]

abbrev sampleLfkDirectProbSB : SizedBytes :=
  ⟨184, streamOf (lfkCycle3Words ++ [1#64])⟩

abbrev emptySB : SizedBytes := ⟨0, 1⟩

/-- Open-term `LFK1-Direct` kernel-checked refutation over arbitrary `[IntModule α]` via
`lfk_direct_unsat_sound` and `hypsHoldK`, taking ZERO certificate (`emptySB`)! -/
theorem test_lfk_direct_open_term {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    (x0 x1 x2 : α)
    (h0 : (3 : Int) • x0 ≤ (2 : Int) • x1 + x2)
    (h1 : (3 : Int) • x1 ≤ (2 : Int) • x2 + x0)
    (h2 : (3 : Int) • x2 < (2 : Int) • x0 + x1)
    (hObs : lfkDirectPost (sizedInputs #[sampleLfkDirectProbSB, emptySB]) ⟨1#64, #[]⟩) :
    False := by
  let ctx : Context α := .branch 1 (.leaf x0) (.branch 2 (.leaf x1) (.leaf x2))
  refine lfk_direct_unsat_sound hObs rfl ctx ?_
  show (3 : Int) • x0 + ((-2 : Int) • x1 + ((-1 : Int) • x2 + 0)) ≤ 0 ∧
       (3 : Int) • x1 + ((-2 : Int) • x2 + ((-1 : Int) • x0 + 0)) ≤ 0 ∧
       (3 : Int) • x2 + ((-2 : Int) • x0 + ((-1 : Int) • x1 + 0)) < 0 ∧ True
  exact ⟨lfk_norm_le_3_2_1 h0, lfk_norm_le_3_2_1 h1, lfk_norm_lt_3_2_1 h2, trivial⟩

assert_std3 test_lfk_direct_open_term

end LeanQbeTest.T.GrindDirectLinarithTest
