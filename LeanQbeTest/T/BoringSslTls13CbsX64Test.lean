/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Crypto.CbsCbb.Cert
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Crypto.CbsCbb.Cert

/-!
# SysV x86-64 `byteSem` Realization: BoringSSL `CBS` / `CBB` (`BoringSslTls13CbsX64Test`)

Arch-isolated (`0` `Arm64` imports, strict `[M6]` private-import leaf test, `<= std3`):
- 4-shard `x64_chain_image` + `cbsCbbX64Real : Realization byteSem cbsCbbUnit` exporting
  `["cbs_cbb_roundtrip_entry"]`, with soundness, totality, and consistency theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13CbsX64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.CbsCbb
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

/-! ## 0. Architecture-Isolation Guard (`0` `Arm64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let armMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !armMods.isEmpty then
    throwError "BoringSslTls13CbsX64Test leaked Arm64 imports: {armMods.toList}"

/-! ## 1. 4-Shard `x64_chain_image` & `cbsCbbX64Real` -/

open scoped LeanQbe.T in
linked_seg_cert! cbsCbbX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean cbsCbbUnit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

private noncomputable def cbsCs0 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨cbsCbbX64Cert.aux.c0_ext, cbsCbbX64Cert.aux.c0_fns,
      cbsCbbX64Cert.aux.c0_hints, 4096, cbsCbbX64Cert.aux.c0_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c1_ext, cbsCbbX64Cert.aux.c1_fns,
      cbsCbbX64Cert.aux.c1_hints, 4096, cbsCbbX64Cert.aux.c1_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c2_ext, cbsCbbX64Cert.aux.c2_fns,
      cbsCbbX64Cert.aux.c2_hints, 4096, cbsCbbX64Cert.aux.c2_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c3_ext, cbsCbbX64Cert.aux.c3_fns,
      cbsCbbX64Cert.aux.c3_hints, 4096, cbsCbbX64Cert.aux.c3_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c4_ext, cbsCbbX64Cert.aux.c4_fns,
      cbsCbbX64Cert.aux.c4_hints, 4096, cbsCbbX64Cert.aux.c4_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c5_ext, cbsCbbX64Cert.aux.c5_fns,
      cbsCbbX64Cert.aux.c5_hints, 4096, cbsCbbX64Cert.aux.c5_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c6_ext, cbsCbbX64Cert.aux.c6_fns,
      cbsCbbX64Cert.aux.c6_hints, 4096, cbsCbbX64Cert.aux.c6_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c7_ext, cbsCbbX64Cert.aux.c7_fns,
      cbsCbbX64Cert.aux.c7_hints, 4096, cbsCbbX64Cert.aux.c7_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c8_ext, cbsCbbX64Cert.aux.c8_fns,
      cbsCbbX64Cert.aux.c8_hints, 4096, cbsCbbX64Cert.aux.c8_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c9_ext, cbsCbbX64Cert.aux.c9_fns,
      cbsCbbX64Cert.aux.c9_hints, 4096, cbsCbbX64Cert.aux.c9_compiled⟩ ]

private noncomputable def cbsCs1 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨cbsCbbX64Cert.aux.c10_ext, cbsCbbX64Cert.aux.c10_fns,
      cbsCbbX64Cert.aux.c10_hints, 4096, cbsCbbX64Cert.aux.c10_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c11_ext, cbsCbbX64Cert.aux.c11_fns,
      cbsCbbX64Cert.aux.c11_hints, 4096, cbsCbbX64Cert.aux.c11_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c12_ext, cbsCbbX64Cert.aux.c12_fns,
      cbsCbbX64Cert.aux.c12_hints, 4096, cbsCbbX64Cert.aux.c12_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c13_ext, cbsCbbX64Cert.aux.c13_fns,
      cbsCbbX64Cert.aux.c13_hints, 4096, cbsCbbX64Cert.aux.c13_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c14_ext, cbsCbbX64Cert.aux.c14_fns,
      cbsCbbX64Cert.aux.c14_hints, 4096, cbsCbbX64Cert.aux.c14_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c15_ext, cbsCbbX64Cert.aux.c15_fns,
      cbsCbbX64Cert.aux.c15_hints, 4096, cbsCbbX64Cert.aux.c15_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c16_ext, cbsCbbX64Cert.aux.c16_fns,
      cbsCbbX64Cert.aux.c16_hints, 4096, cbsCbbX64Cert.aux.c16_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c17_ext, cbsCbbX64Cert.aux.c17_fns,
      cbsCbbX64Cert.aux.c17_hints, 4096, cbsCbbX64Cert.aux.c17_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c18_ext, cbsCbbX64Cert.aux.c18_fns,
      cbsCbbX64Cert.aux.c18_hints, 4096, cbsCbbX64Cert.aux.c18_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c19_ext, cbsCbbX64Cert.aux.c19_fns,
      cbsCbbX64Cert.aux.c19_hints, 4096, cbsCbbX64Cert.aux.c19_compiled⟩ ]

private noncomputable def cbsCs2 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨cbsCbbX64Cert.aux.c20_ext, cbsCbbX64Cert.aux.c20_fns,
      cbsCbbX64Cert.aux.c20_hints, 4096, cbsCbbX64Cert.aux.c20_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c21_ext, cbsCbbX64Cert.aux.c21_fns,
      cbsCbbX64Cert.aux.c21_hints, 4096, cbsCbbX64Cert.aux.c21_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c22_ext, cbsCbbX64Cert.aux.c22_fns,
      cbsCbbX64Cert.aux.c22_hints, 4096, cbsCbbX64Cert.aux.c22_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c23_ext, cbsCbbX64Cert.aux.c23_fns,
      cbsCbbX64Cert.aux.c23_hints, 4096, cbsCbbX64Cert.aux.c23_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c24_ext, cbsCbbX64Cert.aux.c24_fns,
      cbsCbbX64Cert.aux.c24_hints, 4096, cbsCbbX64Cert.aux.c24_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c25_ext, cbsCbbX64Cert.aux.c25_fns,
      cbsCbbX64Cert.aux.c25_hints, 4096, cbsCbbX64Cert.aux.c25_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c26_ext, cbsCbbX64Cert.aux.c26_fns,
      cbsCbbX64Cert.aux.c26_hints, 4096, cbsCbbX64Cert.aux.c26_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c27_ext, cbsCbbX64Cert.aux.c27_fns,
      cbsCbbX64Cert.aux.c27_hints, 4096, cbsCbbX64Cert.aux.c27_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c28_ext, cbsCbbX64Cert.aux.c28_fns,
      cbsCbbX64Cert.aux.c28_hints, 4096, cbsCbbX64Cert.aux.c28_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c29_ext, cbsCbbX64Cert.aux.c29_fns,
      cbsCbbX64Cert.aux.c29_hints, 4096, cbsCbbX64Cert.aux.c29_compiled⟩ ]

private noncomputable def cbsCs3 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨cbsCbbX64Cert.aux.c30_ext, cbsCbbX64Cert.aux.c30_fns,
      cbsCbbX64Cert.aux.c30_hints, 4096, cbsCbbX64Cert.aux.c30_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c31_ext, cbsCbbX64Cert.aux.c31_fns,
      cbsCbbX64Cert.aux.c31_hints, 4096, cbsCbbX64Cert.aux.c31_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c32_ext, cbsCbbX64Cert.aux.c32_fns,
      cbsCbbX64Cert.aux.c32_hints, 4096, cbsCbbX64Cert.aux.c32_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c33_ext, cbsCbbX64Cert.aux.c33_fns,
      cbsCbbX64Cert.aux.c33_hints, 4096, cbsCbbX64Cert.aux.c33_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c34_ext, cbsCbbX64Cert.aux.c34_fns,
      cbsCbbX64Cert.aux.c34_hints, 4096, cbsCbbX64Cert.aux.c34_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c35_ext, cbsCbbX64Cert.aux.c35_fns,
      cbsCbbX64Cert.aux.c35_hints, 4096, cbsCbbX64Cert.aux.c35_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c36_ext, cbsCbbX64Cert.aux.c36_fns,
      cbsCbbX64Cert.aux.c36_hints, 4096, cbsCbbX64Cert.aux.c36_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c37_ext, cbsCbbX64Cert.aux.c37_fns,
      cbsCbbX64Cert.aux.c37_hints, 4096, cbsCbbX64Cert.aux.c37_compiled⟩
  , ⟨cbsCbbX64Cert.aux.c38_ext, cbsCbbX64Cert.aux.c38_fns,
      cbsCbbX64Cert.aux.c38_hints, 4096, cbsCbbX64Cert.aux.c38_compiled⟩ ]

private noncomputable def cbsDs0 : _root_.Program := chunksCode cbsCs0
private noncomputable def cbsDs1 : _root_.Program := chunksCode cbsCs1
private noncomputable def cbsDs2 : _root_.Program := chunksCode cbsCs2
private noncomputable def cbsDs3 : _root_.Program := chunksCode cbsCs3

private theorem cbsCbbX64Chunks_eq :
    cbsCbbX64Cert.chunks = cbsCs0 ++ (cbsCs1 ++ (cbsCs2 ++ cbsCs3)) := rfl

private theorem cbsCbbX64Code_eq_flatten :
    cbsCbbX64Cert.code = [cbsDs0, cbsDs1, cbsDs2, cbsDs3].flatten := by
  change chunksCode cbsCbbX64Cert.chunks = cbsDs0 ++ (cbsDs1 ++ (cbsDs2 ++ (cbsDs3 ++ [])))
  rw [cbsCbbX64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append]
  simp only [cbsDs0, cbsDs1, cbsDs2, cbsDs3, List.append_nil]

x64_sketch_shard cbsSk0 := cbsDs0
x64_sketch_shard cbsSk1 := cbsDs1
x64_sketch_shard cbsSk2 := cbsDs2
x64_sketch_shard cbsSk3 := cbsDs3

x64_img_meta cbsCbbX64Meta := [cbsSk0, cbsSk1, cbsSk2, cbsSk3]
  exports ["cbs_cbb_roundtrip_entry"]
  (sortSlices := 4)

x64_encode_shard cbsEnc0 := cbsDs0 from cbsCbbX64Meta at 0
x64_encode_shard cbsEnc1 := cbsDs1 from cbsCbbX64Meta at 1
x64_encode_shard cbsEnc2 := cbsDs2 from cbsCbbX64Meta at 2
x64_encode_shard cbsEnc3 := cbsDs3 from cbsCbbX64Meta at 3

x64_img_lit cbsCbbX64Img := cbsCbbX64Meta
  with [cbsEnc0.rawNat, cbsEnc1.rawNat, cbsEnc2.rawNat, cbsEnc3.rawNat]
  exports ["cbs_cbb_roundtrip_entry"]

x64_check_shard cbsChk0 := cbsDs0 with cbsEnc0 on cbsCbbX64Img using cbsCbbX64Meta at 0
x64_check_shard cbsChk1 := cbsDs1 with cbsEnc1 on cbsCbbX64Img using cbsCbbX64Meta at 1
x64_check_shard cbsChk2 := cbsDs2 with cbsEnc2 on cbsCbbX64Img using cbsCbbX64Meta at 2
x64_check_shard cbsChk3 := cbsDs3 with cbsEnc3 on cbsCbbX64Img using cbsCbbX64Meta at 3

x64_chain_image cbsCbbX64Img := cbsCbbX64Cert.code
  from [cbsDs0, cbsDs1, cbsDs2, cbsDs3]
  with [cbsChk0, cbsChk1, cbsChk2, cbsChk3]
  using cbsCbbX64Meta
  proof cbsCbbX64Code_eq_flatten

private theorem abiClean_append (a b : _root_.Program)
    (ha : abiClean a = true) (hb : abiClean b = true) : abiClean (a ++ b) = true := by
  rw [abiClean_iff_forall] at ha hb ⊢
  intro d hd; rcases List.mem_append.mp hd with h | h
  · exact ha d h
  · exact hb d h

private theorem noBareRelLabelProg_append (a b : _root_.Program)
    (ha : noBareRelLabelProg a = true) (hb : noBareRelLabelProg b = true) :
    noBareRelLabelProg (a ++ b) = true := by
  unfold noBareRelLabelProg at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private theorem cbsDs0_abi : abiClean cbsDs0 = true := by t_kernel_rfl
private theorem cbsDs1_abi : abiClean cbsDs1 = true := by t_kernel_rfl
private theorem cbsDs2_abi : abiClean cbsDs2 = true := by t_kernel_rfl
private theorem cbsDs3_abi : abiClean cbsDs3 = true := by t_kernel_rfl

theorem cbsCbbX64_abiClean : abiClean cbsCbbX64Cert.code = true := by
  rw [cbsCbbX64Code_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  exact abiClean_append _ _ cbsDs0_abi
    (abiClean_append _ _ cbsDs1_abi (abiClean_append _ _ cbsDs2_abi cbsDs3_abi))

private theorem cbsDs0_nbr : noBareRelLabelProg cbsDs0 = true := by t_kernel_rfl
private theorem cbsDs1_nbr : noBareRelLabelProg cbsDs1 = true := by t_kernel_rfl
private theorem cbsDs2_nbr : noBareRelLabelProg cbsDs2 = true := by t_kernel_rfl
private theorem cbsDs3_nbr : noBareRelLabelProg cbsDs3 = true := by t_kernel_rfl

theorem cbsCbbX64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + cbsCbbX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (cbsCbbX64Img.hostOf base).prog = true := by
  intro _ _
  change noBareRelLabelProg cbsCbbX64Cert.code = true
  rw [cbsCbbX64Code_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  exact noBareRelLabelProg_append _ _ cbsDs0_nbr
    (noBareRelLabelProg_append _ _ cbsDs1_nbr
      (noBareRelLabelProg_append _ _ cbsDs2_nbr cbsDs3_nbr))

noncomputable def cbsCbbX64Real : Realization byteSem cbsCbbUnit :=
  realizeLinked cbsCbbUnit cbsCbbX64Cert (by decide) cbsCbbX64Img
    ["cbs_cbb_roundtrip_entry"]
    (ImageOk.of_checkValidNat cbsCbbX64Img.valid) cbsCbbX64Img.hostOf cbsCbbX64Img.loaded
    cbsCbbX64_abiClean cbsCbbX64_noBareRelLabel

theorem cbsCbbX64_sound {label ctx : List UInt8} {obs : NativeObs}
    (hfit : label.length + ctx.length + 688 ≤ maxNativeArenaBytes)
    (hret : cbsCbbX64Real.image.Returns byteSem "cbs_cbb_roundtrip_entry"
      cbsCbbRoundtripAbi #[label, ctx] obs) :
    let expected :=
      encodeU16BE ((encodeHkdfLabel 32 label ctx).length + 4) ++
        encodeHkdfLabel 32 label ctx ++ [0x01, 0x02, 0x03, 0x04]
    obs.outs.size = 1 ∧
    obs.outs[0]!.length = 520 ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 1#64 ↔ label.length ≤ 249 ∧ ctx.length ≤ 255) ∧
    (obs.rc = 1#64 → obs.outs[0]!.take expected.length = expected) :=
  cbsCbbRoundtrip_realized_sound cbsCbbX64Real (by decide) hfit hret

theorem cbsCbbX64_exists_returns {label ctx : List UInt8}
    (hfit : label.length + ctx.length + 688 ≤ maxNativeArenaBytes) :
    ∃ obs,
      cbsCbbX64Real.image.Returns byteSem "cbs_cbb_roundtrip_entry"
        cbsCbbRoundtripAbi #[label, ctx] obs ∧
      cbsCbbRoundtripProc.Returns #[label, ctx] obs ∧
      cbsCbbRoundtripPost #[label, ctx] obs :=
  cbsCbbRoundtrip_realized_exists_returns cbsCbbX64Real (by decide) hfit

theorem cbsCbbX64_consistent {label ctx : List UInt8}
    (hfit : label.length + ctx.length + 688 ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec cbsCbbUnit "cbs_cbb_roundtrip_entry" cbsCbbRoundtripAbi
        cbsCbbRoundtripDom (fun _ _ => False) :=
  cbsCbbRoundtrip_realized_consistent cbsCbbX64Real (by decide) hfit

/-! ## 2. Strict `<= std3` Kernel Axiom Audit -/

private noncomputable def cbsCbbX64_std3_bundle :=
  PProd.mk cbsCbbX64Cert <| PProd.mk cbsCbbX64Img.valid <| PProd.mk cbsCbbX64Img.chain <|
  PProd.mk cbsCbbX64Img.loaded <| PProd.mk cbsCbbX64_abiClean <|
  PProd.mk cbsCbbX64_noBareRelLabel <| PProd.mk cbsCbbX64Real <|
  PProd.mk (@cbsCbbX64_sound) <| PProd.mk (@cbsCbbX64_exists_returns) (@cbsCbbX64_consistent)

#assert_std3 cbsCbbX64_std3_bundle

end LeanQbeTest.T.BoringSslTls13CbsX64Test
