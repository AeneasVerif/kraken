/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Examples.Crypto.CbsCbb.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Crypto.CbsCbb.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed AAPCS64 AArch64 `byteSem` Realization for `CbsCbb` (`BoringSslTls13CbsArm64Test`)

Arch-isolated (`0` `Amd64` / `Kraken.X64` imports, strict `[M6]` private-import leaf test,
`<= std3`):
1. 4-shard `arm64_chain_image` certificate and `cbsCbbArm64Real : Realization byteSem cbsCbbUnit`
   (`"cbs_cbb_roundtrip_entry"`).
2. AArch64 `byteSem` soundness, totality (`exists_returns`), and consistency (`consistent`).
3. `#assert_std3` kernel environment guards across all AArch64 declarations.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13CbsArm64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Crypto.CbsCbb

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Kraken.X64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64Mods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64Mods.isEmpty then
    throwError "BoringSslTls13CbsArm64Test leaked x86-64 imports: {x64Mods.toList}"

/-! ## 1. `cbsCbbUnit` 4-Shard AAPCS64 Realization, Soundness, Totality, & Consistency -/

open scoped LeanQbe.T in
linked_seg_cert! cbsCbbArm64Cert
  armTarget armLayout armLegalTarget armLabelClean cbsCbbUnit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

private noncomputable def cbsCs0 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨cbsCbbArm64Cert.aux.c0_ext, cbsCbbArm64Cert.aux.c0_fns,
      cbsCbbArm64Cert.aux.c0_hints, 4096, cbsCbbArm64Cert.aux.c0_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c1_ext, cbsCbbArm64Cert.aux.c1_fns,
      cbsCbbArm64Cert.aux.c1_hints, 4096, cbsCbbArm64Cert.aux.c1_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c2_ext, cbsCbbArm64Cert.aux.c2_fns,
      cbsCbbArm64Cert.aux.c2_hints, 4096, cbsCbbArm64Cert.aux.c2_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c3_ext, cbsCbbArm64Cert.aux.c3_fns,
      cbsCbbArm64Cert.aux.c3_hints, 4096, cbsCbbArm64Cert.aux.c3_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c4_ext, cbsCbbArm64Cert.aux.c4_fns,
      cbsCbbArm64Cert.aux.c4_hints, 4096, cbsCbbArm64Cert.aux.c4_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c5_ext, cbsCbbArm64Cert.aux.c5_fns,
      cbsCbbArm64Cert.aux.c5_hints, 4096, cbsCbbArm64Cert.aux.c5_compiled⟩ ]

private noncomputable def cbsCs1 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨cbsCbbArm64Cert.aux.c6_ext, cbsCbbArm64Cert.aux.c6_fns,
      cbsCbbArm64Cert.aux.c6_hints, 4096, cbsCbbArm64Cert.aux.c6_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c7_ext, cbsCbbArm64Cert.aux.c7_fns,
      cbsCbbArm64Cert.aux.c7_hints, 4096, cbsCbbArm64Cert.aux.c7_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c8_ext, cbsCbbArm64Cert.aux.c8_fns,
      cbsCbbArm64Cert.aux.c8_hints, 4096, cbsCbbArm64Cert.aux.c8_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c9_ext, cbsCbbArm64Cert.aux.c9_fns,
      cbsCbbArm64Cert.aux.c9_hints, 4096, cbsCbbArm64Cert.aux.c9_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c10_ext, cbsCbbArm64Cert.aux.c10_fns,
      cbsCbbArm64Cert.aux.c10_hints, 4096, cbsCbbArm64Cert.aux.c10_compiled⟩ ]

private noncomputable def cbsCs2 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨cbsCbbArm64Cert.aux.c11_ext, cbsCbbArm64Cert.aux.c11_fns,
      cbsCbbArm64Cert.aux.c11_hints, 4096, cbsCbbArm64Cert.aux.c11_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c12_ext, cbsCbbArm64Cert.aux.c12_fns,
      cbsCbbArm64Cert.aux.c12_hints, 4096, cbsCbbArm64Cert.aux.c12_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c13_ext, cbsCbbArm64Cert.aux.c13_fns,
      cbsCbbArm64Cert.aux.c13_hints, 4096, cbsCbbArm64Cert.aux.c13_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c14_ext, cbsCbbArm64Cert.aux.c14_fns,
      cbsCbbArm64Cert.aux.c14_hints, 4096, cbsCbbArm64Cert.aux.c14_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c15_ext, cbsCbbArm64Cert.aux.c15_fns,
      cbsCbbArm64Cert.aux.c15_hints, 4096, cbsCbbArm64Cert.aux.c15_compiled⟩ ]

private noncomputable def cbsCs3 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨cbsCbbArm64Cert.aux.c16_ext, cbsCbbArm64Cert.aux.c16_fns,
      cbsCbbArm64Cert.aux.c16_hints, 4096, cbsCbbArm64Cert.aux.c16_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c17_ext, cbsCbbArm64Cert.aux.c17_fns,
      cbsCbbArm64Cert.aux.c17_hints, 4096, cbsCbbArm64Cert.aux.c17_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c18_ext, cbsCbbArm64Cert.aux.c18_fns,
      cbsCbbArm64Cert.aux.c18_hints, 4096, cbsCbbArm64Cert.aux.c18_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c19_ext, cbsCbbArm64Cert.aux.c19_fns,
      cbsCbbArm64Cert.aux.c19_hints, 4096, cbsCbbArm64Cert.aux.c19_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c20_ext, cbsCbbArm64Cert.aux.c20_fns,
      cbsCbbArm64Cert.aux.c20_hints, 4096, cbsCbbArm64Cert.aux.c20_compiled⟩
  , ⟨cbsCbbArm64Cert.aux.c21_ext, cbsCbbArm64Cert.aux.c21_fns,
      cbsCbbArm64Cert.aux.c21_hints, 4096, cbsCbbArm64Cert.aux.c21_compiled⟩ ]

private noncomputable def cbsDs0 : _root_.Program := chunksCode cbsCs0
private noncomputable def cbsDs1 : _root_.Program := chunksCode cbsCs1
private noncomputable def cbsDs2 : _root_.Program := chunksCode cbsCs2
private noncomputable def cbsDs3 : _root_.Program := chunksCode cbsCs3

private theorem cbsCbbArm64Chunks_eq :
    cbsCbbArm64Cert.chunks = cbsCs0 ++ (cbsCs1 ++ (cbsCs2 ++ cbsCs3)) := rfl

private theorem cbsCbbArm64Code_eq_flatten :
    cbsCbbArm64Cert.code = [cbsDs0, cbsDs1, cbsDs2, cbsDs3].flatten := by
  change chunksCode cbsCbbArm64Cert.chunks = cbsDs0 ++ (cbsDs1 ++ (cbsDs2 ++ (cbsDs3 ++ [])))
  rw [cbsCbbArm64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append]
  simp only [cbsDs0, cbsDs1, cbsDs2, cbsDs3, List.append_nil]

private theorem cbsCbbArm64Code_unique : ∀ (i j : Nat) (l : String),
    cbsCbbArm64Cert.code[i]? = some (.label l) →
    cbsCbbArm64Cert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts cbsCbbArm64Cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    cbsCbbArm64Cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

arm64_meta_shard cbsSk0 := cbsDs0
arm64_meta_shard cbsSk1 := cbsDs1
arm64_meta_shard cbsSk2 := cbsDs2
arm64_meta_shard cbsSk3 := cbsDs3

arm64_img_meta cbsCbbArm64Meta := [cbsSk0, cbsSk1, cbsSk2, cbsSk3]
  exports ["cbs_cbb_roundtrip_entry"]
  allowDup

arm64_encode_shard cbsEnc0 := cbsDs0 from cbsCbbArm64Meta at 0
arm64_encode_shard cbsEnc1 := cbsDs1 from cbsCbbArm64Meta at 1
arm64_encode_shard cbsEnc2 := cbsDs2 from cbsCbbArm64Meta at 2
arm64_encode_shard cbsEnc3 := cbsDs3 from cbsCbbArm64Meta at 3

arm64_img_lit cbsCbbArm64Img := cbsCbbArm64Meta
  with [cbsEnc0, cbsEnc1, cbsEnc2, cbsEnc3]
  exports ["cbs_cbb_roundtrip_entry"]

arm64_walk_shard cbsWk0 := cbsDs0 on cbsCbbArm64Img using cbsCbbArm64Meta at 0
arm64_walk_shard cbsWk1 := cbsDs1 on cbsCbbArm64Img using cbsCbbArm64Meta at 1
arm64_walk_shard cbsWk2 := cbsDs2 on cbsCbbArm64Img using cbsCbbArm64Meta at 2
arm64_walk_shard cbsWk3 := cbsDs3 on cbsCbbArm64Img using cbsCbbArm64Meta at 3

arm64_chain_image cbsCbbArm64Img := cbsCbbArm64Cert.code
  from [cbsDs0, cbsDs1, cbsDs2, cbsDs3]
  with [cbsWk0, cbsWk1, cbsWk2, cbsWk3]
  unique cbsCbbArm64Code_unique
  proof cbsCbbArm64Code_eq_flatten

theorem cbsCbbArm64_abiClean : abiClean cbsCbbArm64Cert.code = true := by
  t_kernel_rfl

private theorem cbsCbbArm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + cbsCbbArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf cbsCbbArm64Img.core base).prog = true :=
  fun _ _ => by rw [imageHostOf_prog]; t_kernel_rfl

private noncomputable def cbsCbbArm64RealRaw : Realization byteSem cbsCbbUnit :=
  realizeLinked cbsCbbUnit cbsCbbArm64Cert (by decide)
    cbsCbbArm64Img.image cbsCbbExports
    (ImageOk.of_checkValidNat (checkImageCore_validNat cbsCbbArm64Img.core))
    (imageHostOf cbsCbbArm64Img.core) cbsCbbArm64Img.hosts
    cbsCbbArm64_abiClean cbsCbbArm64_noLitAddr

private theorem cbsCbbArm64Real_lift :
    ∀ {fn abi dom post}, fn ∈ cbsCbbExports →
      QbeCallSpec cbsCbbUnit fn abi dom post →
      cbsCbbArm64Img.image.Spec byteSem dom fn abi post :=
  cbsCbbArm64RealRaw.lift

/-- Closed host-free AArch64 realization of `cbsCbbUnit` (`0` build hypotheses, `<= std3`). -/
@[native_realization] noncomputable def cbsCbbArm64Real : Realization byteSem cbsCbbUnit :=
  Realization.mk cbsCbbArm64Img.image cbsCbbExports cbsCbbArm64Real_lift

theorem cbsCbbArm64_sound {label ctx : List UInt8} {obs : NativeObs}
    (hfit : label.length + ctx.length + 688 ≤ maxNativeArenaBytes)
    (hret : cbsCbbArm64Real.image.Returns byteSem "cbs_cbb_roundtrip_entry"
      cbsCbbRoundtripAbi #[label, ctx] obs) :
    let expected :=
      encodeU16BE ((encodeHkdfLabel 32 label ctx).length + 4) ++
        encodeHkdfLabel 32 label ctx ++ [0x01, 0x02, 0x03, 0x04]
    obs.outs.size = 1 ∧
    obs.outs[0]!.length = 520 ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 1#64 ↔ label.length ≤ 249 ∧ ctx.length ≤ 255) ∧
    (obs.rc = 1#64 → obs.outs[0]!.take expected.length = expected) :=
  cbsCbbRoundtrip_realized_sound cbsCbbArm64Real (by decide) hfit hret

theorem cbsCbbArm64_exists_returns {label ctx : List UInt8}
    (hfit : label.length + ctx.length + 688 ≤ maxNativeArenaBytes) :
    ∃ obs,
      cbsCbbArm64Real.image.Returns byteSem "cbs_cbb_roundtrip_entry"
        cbsCbbRoundtripAbi #[label, ctx] obs ∧
      cbsCbbRoundtripProc.Returns #[label, ctx] obs ∧
      cbsCbbRoundtripPost #[label, ctx] obs :=
  cbsCbbRoundtrip_realized_exists_returns cbsCbbArm64Real (by decide) hfit

theorem cbsCbbArm64_consistent :
    ¬ QbeCallSpec cbsCbbUnit "cbs_cbb_roundtrip_entry" cbsCbbRoundtripAbi
        cbsCbbRoundtripDom (fun _ _ => False) :=
  cbsCbbRoundtrip_realized_consistent cbsCbbArm64Real (by decide)
    (label := []) (ctx := []) (by decide)

/-! ## 2. `#assert_std3` Kernel Environment Guards (`<= std3`) -/

#assert_std3 cbsCbbArm64_abiClean
#assert_std3 cbsCbbArm64Real
#assert_std3 cbsCbbArm64_sound
#assert_std3 cbsCbbArm64_exists_returns
#assert_std3 cbsCbbArm64_consistent

end LeanQbeTest.T.BoringSslTls13CbsArm64Test
