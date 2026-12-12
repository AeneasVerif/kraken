/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Crypto.Tls13.Cert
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
meta import LeanQbe.T.Examples.Crypto.Tls13.Cert

/-!
# SysV x86-64 `byteSem` Realization: TLS 1.3 `TLS_AES_256_GCM_SHA384` Key Schedule

Arch-isolated (`0` `Arm64` imports, strict `[M6]` private-import leaf test, `<= std3`):
- 4-shard `x64_chain_image` + `tls13KeySched384X64Real : Realization byteSem tls13KeySched384Unit`
  exporting `["tls13_key_schedule_sha384"]`, with soundness, totality, and consistency theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13Ks384X64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

/-! ## 0. Architecture-Isolation Guard (`0` `Arm64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let armMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !armMods.isEmpty then
    throwError "BoringSslTls13Ks384X64Test leaked Arm64 imports: {armMods.toList}"

/-! ## 1. 4-Shard `x64_chain_image` & `tls13KeySched384X64Real` -/

open scoped LeanQbe.T in
linked_seg_cert! tls13KeySched384X64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean tls13KeySched384Unit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

private noncomputable def ks384Cs0 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13KeySched384X64Cert.aux.c0_ext, tls13KeySched384X64Cert.aux.c0_fns,
      tls13KeySched384X64Cert.aux.c0_hints, 4096, tls13KeySched384X64Cert.aux.c0_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c1_ext, tls13KeySched384X64Cert.aux.c1_fns,
      tls13KeySched384X64Cert.aux.c1_hints, 4096, tls13KeySched384X64Cert.aux.c1_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c2_ext, tls13KeySched384X64Cert.aux.c2_fns,
      tls13KeySched384X64Cert.aux.c2_hints, 4096, tls13KeySched384X64Cert.aux.c2_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c3_ext, tls13KeySched384X64Cert.aux.c3_fns,
      tls13KeySched384X64Cert.aux.c3_hints, 4096, tls13KeySched384X64Cert.aux.c3_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c4_ext, tls13KeySched384X64Cert.aux.c4_fns,
      tls13KeySched384X64Cert.aux.c4_hints, 4096, tls13KeySched384X64Cert.aux.c4_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c5_ext, tls13KeySched384X64Cert.aux.c5_fns,
      tls13KeySched384X64Cert.aux.c5_hints, 4096, tls13KeySched384X64Cert.aux.c5_compiled⟩ ]

private noncomputable def ks384Cs1 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13KeySched384X64Cert.aux.c6_ext, tls13KeySched384X64Cert.aux.c6_fns,
      tls13KeySched384X64Cert.aux.c6_hints, 4096, tls13KeySched384X64Cert.aux.c6_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c7_ext, tls13KeySched384X64Cert.aux.c7_fns,
      tls13KeySched384X64Cert.aux.c7_hints, 4096, tls13KeySched384X64Cert.aux.c7_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c8_ext, tls13KeySched384X64Cert.aux.c8_fns,
      tls13KeySched384X64Cert.aux.c8_hints, 4096, tls13KeySched384X64Cert.aux.c8_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c9_ext, tls13KeySched384X64Cert.aux.c9_fns,
      tls13KeySched384X64Cert.aux.c9_hints, 4096, tls13KeySched384X64Cert.aux.c9_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c10_ext, tls13KeySched384X64Cert.aux.c10_fns,
      tls13KeySched384X64Cert.aux.c10_hints, 4096, tls13KeySched384X64Cert.aux.c10_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c11_ext, tls13KeySched384X64Cert.aux.c11_fns,
      tls13KeySched384X64Cert.aux.c11_hints, 4096, tls13KeySched384X64Cert.aux.c11_compiled⟩ ]

private noncomputable def ks384Cs2 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13KeySched384X64Cert.aux.c12_ext, tls13KeySched384X64Cert.aux.c12_fns,
      tls13KeySched384X64Cert.aux.c12_hints, 4096, tls13KeySched384X64Cert.aux.c12_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c13_ext, tls13KeySched384X64Cert.aux.c13_fns,
      tls13KeySched384X64Cert.aux.c13_hints, 4096, tls13KeySched384X64Cert.aux.c13_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c14_ext, tls13KeySched384X64Cert.aux.c14_fns,
      tls13KeySched384X64Cert.aux.c14_hints, 4096, tls13KeySched384X64Cert.aux.c14_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c15_ext, tls13KeySched384X64Cert.aux.c15_fns,
      tls13KeySched384X64Cert.aux.c15_hints, 4096, tls13KeySched384X64Cert.aux.c15_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c16_ext, tls13KeySched384X64Cert.aux.c16_fns,
      tls13KeySched384X64Cert.aux.c16_hints, 4096, tls13KeySched384X64Cert.aux.c16_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c17_ext, tls13KeySched384X64Cert.aux.c17_fns,
      tls13KeySched384X64Cert.aux.c17_hints, 4096, tls13KeySched384X64Cert.aux.c17_compiled⟩ ]

private noncomputable def ks384Cs3 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13KeySched384X64Cert.aux.c18_ext, tls13KeySched384X64Cert.aux.c18_fns,
      tls13KeySched384X64Cert.aux.c18_hints, 4096, tls13KeySched384X64Cert.aux.c18_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c19_ext, tls13KeySched384X64Cert.aux.c19_fns,
      tls13KeySched384X64Cert.aux.c19_hints, 4096, tls13KeySched384X64Cert.aux.c19_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c20_ext, tls13KeySched384X64Cert.aux.c20_fns,
      tls13KeySched384X64Cert.aux.c20_hints, 4096, tls13KeySched384X64Cert.aux.c20_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c21_ext, tls13KeySched384X64Cert.aux.c21_fns,
      tls13KeySched384X64Cert.aux.c21_hints, 4096, tls13KeySched384X64Cert.aux.c21_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c22_ext, tls13KeySched384X64Cert.aux.c22_fns,
      tls13KeySched384X64Cert.aux.c22_hints, 4096, tls13KeySched384X64Cert.aux.c22_compiled⟩
  , ⟨tls13KeySched384X64Cert.aux.c23_ext, tls13KeySched384X64Cert.aux.c23_fns,
      tls13KeySched384X64Cert.aux.c23_hints, 4096, tls13KeySched384X64Cert.aux.c23_compiled⟩ ]

private noncomputable def ks384Ds0 : _root_.Program := chunksCode ks384Cs0
private noncomputable def ks384Ds1 : _root_.Program := chunksCode ks384Cs1
private noncomputable def ks384Ds2 : _root_.Program := chunksCode ks384Cs2
private noncomputable def ks384Ds3 : _root_.Program := chunksCode ks384Cs3

private theorem tls13KeySched384X64Chunks_eq :
    tls13KeySched384X64Cert.chunks = ks384Cs0 ++ (ks384Cs1 ++ (ks384Cs2 ++ ks384Cs3)) := rfl

private theorem tls13KeySched384X64Code_eq_flatten :
    tls13KeySched384X64Cert.code = [ks384Ds0, ks384Ds1, ks384Ds2, ks384Ds3].flatten := by
  change chunksCode tls13KeySched384X64Cert.chunks =
    ks384Ds0 ++ (ks384Ds1 ++ (ks384Ds2 ++ (ks384Ds3 ++ [])))
  rw [tls13KeySched384X64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append]
  simp only [ks384Ds0, ks384Ds1, ks384Ds2, ks384Ds3, List.append_nil]

x64_sketch_shard ks384Sk0 := ks384Ds0
x64_sketch_shard ks384Sk1 := ks384Ds1
x64_sketch_shard ks384Sk2 := ks384Ds2
x64_sketch_shard ks384Sk3 := ks384Ds3

x64_img_meta tls13KeySched384X64Meta := [ks384Sk0, ks384Sk1, ks384Sk2, ks384Sk3]
  exports ["tls13_key_schedule_sha384"]
  (sortSlices := 4)

x64_encode_shard ks384Enc0 := ks384Ds0 from tls13KeySched384X64Meta at 0
x64_encode_shard ks384Enc1 := ks384Ds1 from tls13KeySched384X64Meta at 1
x64_encode_shard ks384Enc2 := ks384Ds2 from tls13KeySched384X64Meta at 2
x64_encode_shard ks384Enc3 := ks384Ds3 from tls13KeySched384X64Meta at 3

x64_img_lit tls13KeySched384X64Img := tls13KeySched384X64Meta
  with [ks384Enc0.rawNat, ks384Enc1.rawNat, ks384Enc2.rawNat, ks384Enc3.rawNat]
  exports ["tls13_key_schedule_sha384"]

x64_check_shard ks384Chk0 := ks384Ds0 with ks384Enc0 on tls13KeySched384X64Img
  using tls13KeySched384X64Meta at 0
x64_check_shard ks384Chk1 := ks384Ds1 with ks384Enc1 on tls13KeySched384X64Img
  using tls13KeySched384X64Meta at 1
x64_check_shard ks384Chk2 := ks384Ds2 with ks384Enc2 on tls13KeySched384X64Img
  using tls13KeySched384X64Meta at 2
x64_check_shard ks384Chk3 := ks384Ds3 with ks384Enc3 on tls13KeySched384X64Img
  using tls13KeySched384X64Meta at 3

x64_chain_image tls13KeySched384X64Img := tls13KeySched384X64Cert.code
  from [ks384Ds0, ks384Ds1, ks384Ds2, ks384Ds3]
  with [ks384Chk0, ks384Chk1, ks384Chk2, ks384Chk3]
  using tls13KeySched384X64Meta
  proof tls13KeySched384X64Code_eq_flatten

theorem tls13KeySched384X64_abiClean :
    abiClean tls13KeySched384X64Cert.code = true := by t_kernel_rfl

theorem tls13KeySched384X64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + tls13KeySched384X64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (tls13KeySched384X64Img.hostOf base).prog = true := by
  intro _ _
  change noBareRelLabelProg tls13KeySched384X64Cert.code = true
  t_kernel_rfl

private noncomputable def tls13KeySched384X64RealRaw :
    Realization byteSem tls13KeySched384Unit :=
  realizeLinked tls13KeySched384Unit tls13KeySched384X64Cert (by decide)
    tls13KeySched384X64Img ["tls13_key_schedule_sha384"]
    (ImageOk.of_checkValidNat tls13KeySched384X64Img.valid)
    tls13KeySched384X64Img.hostOf tls13KeySched384X64Img.loaded
    tls13KeySched384X64_abiClean tls13KeySched384X64_noBareRelLabel

private theorem tls13KeySched384X64Real_lift :
    ∀ {fn abi dom post}, fn ∈ (["tls13_key_schedule_sha384"] : List Sym) →
      QbeCallSpec tls13KeySched384Unit fn abi dom post →
      tls13KeySched384X64Img.Spec byteSem dom fn abi post :=
  tls13KeySched384X64RealRaw.lift

noncomputable def tls13KeySched384X64Real : Realization byteSem tls13KeySched384Unit :=
  Realization.mk tls13KeySched384X64Img ["tls13_key_schedule_sha384"]
    tls13KeySched384X64Real_lift

private theorem tls13KeySched384Dom_of_len {ecdhe32 chSh48 chSf48 : List UInt8}
    (h0 : ecdhe32.length = 32) (h1 : chSh48.length = 48) (h2 : chSf48.length = 48) :
    tls13KeySched384Dom #[ecdhe32, chSh48, chSf48] = true := by
  simp only [tls13KeySched384Dom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, tls13KeySched384Abi, NativeAbi.ofArgs,
      tls13KeySched384WorkBytes]
  · simp [tls13KeySched384Abi, NativeAbi.ofArgs, tls13KeySched384WorkBytes,
      maxNativeArenaBytes, h0, h1, h2]

theorem tls13KeySched384_x64_sound {ins : NativeInputs}
    (hdom : tls13KeySched384Dom ins = true) {obs : NativeObs}
    (hrun : tls13KeySched384X64Real.image.Returns byteSem "tls13_key_schedule_sha384"
      tls13KeySched384Abi ins obs) :
    tls13KeySched384Post ins obs :=
  tls13KeySched384_realized_sound tls13KeySched384X64Real (by decide) hdom hrun

theorem tls13KeySched384_x64_exists_returns {ecdhe32 chSh48 chSf48 : List UInt8}
    (h0 : ecdhe32.length = 32) (h1 : chSh48.length = 48) (h2 : chSf48.length = 48) :
    ∃ obs,
      tls13KeySched384X64Real.image.Returns byteSem "tls13_key_schedule_sha384"
        tls13KeySched384Abi #[ecdhe32, chSh48, chSf48] obs ∧
      tls13KeySched384Post #[ecdhe32, chSh48, chSf48] obs :=
  CodeImage.exists_returns_of_spec
    (tls13KeySched384X64Real.lift (by decide) tls13KeySched384_callSpec)
    (tls13KeySched384Dom_of_len h0 h1 h2)

theorem tls13KeySched384_x64_consistent {ecdhe32 chSh48 chSf48 : List UInt8}
    (h0 : ecdhe32.length = 32) (h1 : chSh48.length = 48) (h2 : chSf48.length = 48) :
    ¬ QbeCallSpec tls13KeySched384Unit "tls13_key_schedule_sha384" tls13KeySched384Abi
        tls13KeySched384Dom (fun _ _ => False) :=
  fun h => CodeImage.domOk_not_spec_false (tls13KeySched384Dom_of_len h0 h1 h2)
    (tls13KeySched384X64Real.lift (by decide) h)

/-! ## 2. Strict `<= std3` Kernel Axiom Audit -/

#assert_std3 tls13KeySched384X64Cert
#assert_std3 tls13KeySched384X64Img.valid
#assert_std3 tls13KeySched384X64Img.chain
#assert_std3 tls13KeySched384X64Img.loaded
#assert_std3 tls13KeySched384X64_abiClean
#assert_std3 tls13KeySched384X64_noBareRelLabel
#assert_std3 tls13KeySched384X64Real
#assert_std3 tls13KeySched384_x64_sound
#assert_std3 tls13KeySched384_x64_exists_returns
#assert_std3 tls13KeySched384_x64_consistent

end LeanQbeTest.T.BoringSslTls13Ks384X64Test
