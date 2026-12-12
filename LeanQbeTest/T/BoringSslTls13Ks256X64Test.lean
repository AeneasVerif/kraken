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
# SysV x86-64 `byteSem` Realization: TLS 1.3 `TLS_AES_128_GCM_SHA256` Key Schedule

Arch-isolated (`0` `Arm64` imports, strict `[M6]` private-import leaf test, `<= std3`):
- 4-shard `x64_chain_image` + `tls13KeySched256X64Real : Realization byteSem tls13KeySched256Unit`
  exporting `["tls13_key_schedule_sha256"]`, with soundness, totality, and consistency theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13Ks256X64Test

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
    throwError "BoringSslTls13Ks256X64Test leaked Arm64 imports: {armMods.toList}"

/-! ## 1. 4-Shard `x64_chain_image` & `tls13KeySched256X64Real` -/

open scoped LeanQbe.T in
linked_seg_cert! tls13KeySched256X64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean tls13KeySched256Unit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

private noncomputable def ks256Cs0 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13KeySched256X64Cert.aux.c0_ext, tls13KeySched256X64Cert.aux.c0_fns,
      tls13KeySched256X64Cert.aux.c0_hints, 4096, tls13KeySched256X64Cert.aux.c0_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c1_ext, tls13KeySched256X64Cert.aux.c1_fns,
      tls13KeySched256X64Cert.aux.c1_hints, 4096, tls13KeySched256X64Cert.aux.c1_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c2_ext, tls13KeySched256X64Cert.aux.c2_fns,
      tls13KeySched256X64Cert.aux.c2_hints, 4096, tls13KeySched256X64Cert.aux.c2_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c3_ext, tls13KeySched256X64Cert.aux.c3_fns,
      tls13KeySched256X64Cert.aux.c3_hints, 4096, tls13KeySched256X64Cert.aux.c3_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c4_ext, tls13KeySched256X64Cert.aux.c4_fns,
      tls13KeySched256X64Cert.aux.c4_hints, 4096, tls13KeySched256X64Cert.aux.c4_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c5_ext, tls13KeySched256X64Cert.aux.c5_fns,
      tls13KeySched256X64Cert.aux.c5_hints, 4096, tls13KeySched256X64Cert.aux.c5_compiled⟩ ]

private noncomputable def ks256Cs1 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13KeySched256X64Cert.aux.c6_ext, tls13KeySched256X64Cert.aux.c6_fns,
      tls13KeySched256X64Cert.aux.c6_hints, 4096, tls13KeySched256X64Cert.aux.c6_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c7_ext, tls13KeySched256X64Cert.aux.c7_fns,
      tls13KeySched256X64Cert.aux.c7_hints, 4096, tls13KeySched256X64Cert.aux.c7_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c8_ext, tls13KeySched256X64Cert.aux.c8_fns,
      tls13KeySched256X64Cert.aux.c8_hints, 4096, tls13KeySched256X64Cert.aux.c8_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c9_ext, tls13KeySched256X64Cert.aux.c9_fns,
      tls13KeySched256X64Cert.aux.c9_hints, 4096, tls13KeySched256X64Cert.aux.c9_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c10_ext, tls13KeySched256X64Cert.aux.c10_fns,
      tls13KeySched256X64Cert.aux.c10_hints, 4096, tls13KeySched256X64Cert.aux.c10_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c11_ext, tls13KeySched256X64Cert.aux.c11_fns,
      tls13KeySched256X64Cert.aux.c11_hints, 4096, tls13KeySched256X64Cert.aux.c11_compiled⟩ ]

private noncomputable def ks256Cs2 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13KeySched256X64Cert.aux.c12_ext, tls13KeySched256X64Cert.aux.c12_fns,
      tls13KeySched256X64Cert.aux.c12_hints, 4096, tls13KeySched256X64Cert.aux.c12_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c13_ext, tls13KeySched256X64Cert.aux.c13_fns,
      tls13KeySched256X64Cert.aux.c13_hints, 4096, tls13KeySched256X64Cert.aux.c13_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c14_ext, tls13KeySched256X64Cert.aux.c14_fns,
      tls13KeySched256X64Cert.aux.c14_hints, 4096, tls13KeySched256X64Cert.aux.c14_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c15_ext, tls13KeySched256X64Cert.aux.c15_fns,
      tls13KeySched256X64Cert.aux.c15_hints, 4096, tls13KeySched256X64Cert.aux.c15_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c16_ext, tls13KeySched256X64Cert.aux.c16_fns,
      tls13KeySched256X64Cert.aux.c16_hints, 4096, tls13KeySched256X64Cert.aux.c16_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c17_ext, tls13KeySched256X64Cert.aux.c17_fns,
      tls13KeySched256X64Cert.aux.c17_hints, 4096, tls13KeySched256X64Cert.aux.c17_compiled⟩ ]

private noncomputable def ks256Cs3 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13KeySched256X64Cert.aux.c18_ext, tls13KeySched256X64Cert.aux.c18_fns,
      tls13KeySched256X64Cert.aux.c18_hints, 4096, tls13KeySched256X64Cert.aux.c18_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c19_ext, tls13KeySched256X64Cert.aux.c19_fns,
      tls13KeySched256X64Cert.aux.c19_hints, 4096, tls13KeySched256X64Cert.aux.c19_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c20_ext, tls13KeySched256X64Cert.aux.c20_fns,
      tls13KeySched256X64Cert.aux.c20_hints, 4096, tls13KeySched256X64Cert.aux.c20_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c21_ext, tls13KeySched256X64Cert.aux.c21_fns,
      tls13KeySched256X64Cert.aux.c21_hints, 4096, tls13KeySched256X64Cert.aux.c21_compiled⟩
  , ⟨tls13KeySched256X64Cert.aux.c22_ext, tls13KeySched256X64Cert.aux.c22_fns,
      tls13KeySched256X64Cert.aux.c22_hints, 4096, tls13KeySched256X64Cert.aux.c22_compiled⟩ ]

private noncomputable def ks256Ds0 : _root_.Program := chunksCode ks256Cs0
private noncomputable def ks256Ds1 : _root_.Program := chunksCode ks256Cs1
private noncomputable def ks256Ds2 : _root_.Program := chunksCode ks256Cs2
private noncomputable def ks256Ds3 : _root_.Program := chunksCode ks256Cs3

private theorem tls13KeySched256X64Chunks_eq :
    tls13KeySched256X64Cert.chunks = ks256Cs0 ++ (ks256Cs1 ++ (ks256Cs2 ++ ks256Cs3)) := rfl

private theorem tls13KeySched256X64Code_eq_flatten :
    tls13KeySched256X64Cert.code = [ks256Ds0, ks256Ds1, ks256Ds2, ks256Ds3].flatten := by
  change chunksCode tls13KeySched256X64Cert.chunks =
    ks256Ds0 ++ (ks256Ds1 ++ (ks256Ds2 ++ (ks256Ds3 ++ [])))
  rw [tls13KeySched256X64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append]
  simp only [ks256Ds0, ks256Ds1, ks256Ds2, ks256Ds3, List.append_nil]

x64_sketch_shard ks256Sk0 := ks256Ds0
x64_sketch_shard ks256Sk1 := ks256Ds1
x64_sketch_shard ks256Sk2 := ks256Ds2
x64_sketch_shard ks256Sk3 := ks256Ds3

x64_img_meta tls13KeySched256X64Meta := [ks256Sk0, ks256Sk1, ks256Sk2, ks256Sk3]
  exports ["tls13_key_schedule_sha256"]
  (sortSlices := 4)

x64_encode_shard ks256Enc0 := ks256Ds0 from tls13KeySched256X64Meta at 0
x64_encode_shard ks256Enc1 := ks256Ds1 from tls13KeySched256X64Meta at 1
x64_encode_shard ks256Enc2 := ks256Ds2 from tls13KeySched256X64Meta at 2
x64_encode_shard ks256Enc3 := ks256Ds3 from tls13KeySched256X64Meta at 3

x64_img_lit tls13KeySched256X64Img := tls13KeySched256X64Meta
  with [ks256Enc0.rawNat, ks256Enc1.rawNat, ks256Enc2.rawNat, ks256Enc3.rawNat]
  exports ["tls13_key_schedule_sha256"]

x64_check_shard ks256Chk0 := ks256Ds0 with ks256Enc0 on tls13KeySched256X64Img
  using tls13KeySched256X64Meta at 0
x64_check_shard ks256Chk1 := ks256Ds1 with ks256Enc1 on tls13KeySched256X64Img
  using tls13KeySched256X64Meta at 1
x64_check_shard ks256Chk2 := ks256Ds2 with ks256Enc2 on tls13KeySched256X64Img
  using tls13KeySched256X64Meta at 2
x64_check_shard ks256Chk3 := ks256Ds3 with ks256Enc3 on tls13KeySched256X64Img
  using tls13KeySched256X64Meta at 3

x64_chain_image tls13KeySched256X64Img := tls13KeySched256X64Cert.code
  from [ks256Ds0, ks256Ds1, ks256Ds2, ks256Ds3]
  with [ks256Chk0, ks256Chk1, ks256Chk2, ks256Chk3]
  using tls13KeySched256X64Meta
  proof tls13KeySched256X64Code_eq_flatten

theorem tls13KeySched256X64_abiClean :
    abiClean tls13KeySched256X64Cert.code = true := by t_kernel_rfl

theorem tls13KeySched256X64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + tls13KeySched256X64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (tls13KeySched256X64Img.hostOf base).prog = true := by
  intro _ _
  change noBareRelLabelProg tls13KeySched256X64Cert.code = true
  t_kernel_rfl

private noncomputable def tls13KeySched256X64RealRaw :
    Realization byteSem tls13KeySched256Unit :=
  realizeLinked tls13KeySched256Unit tls13KeySched256X64Cert (by decide)
    tls13KeySched256X64Img ["tls13_key_schedule_sha256"]
    (ImageOk.of_checkValidNat tls13KeySched256X64Img.valid)
    tls13KeySched256X64Img.hostOf tls13KeySched256X64Img.loaded
    tls13KeySched256X64_abiClean tls13KeySched256X64_noBareRelLabel

private theorem tls13KeySched256X64Real_lift :
    ∀ {fn abi dom post}, fn ∈ (["tls13_key_schedule_sha256"] : List Sym) →
      QbeCallSpec tls13KeySched256Unit fn abi dom post →
      tls13KeySched256X64Img.Spec byteSem dom fn abi post :=
  tls13KeySched256X64RealRaw.lift

noncomputable def tls13KeySched256X64Real : Realization byteSem tls13KeySched256Unit :=
  Realization.mk tls13KeySched256X64Img ["tls13_key_schedule_sha256"]
    tls13KeySched256X64Real_lift

private theorem tls13KeySched256Dom_of_len {ecdhe32 chSh32 chSf32 : List UInt8}
    (h0 : ecdhe32.length = 32) (h1 : chSh32.length = 32) (h2 : chSf32.length = 32) :
    tls13KeySched256Dom #[ecdhe32, chSh32, chSf32] = true := by
  simp only [tls13KeySched256Dom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, tls13KeySched256Abi, NativeAbi.ofArgs,
      tls13KeySched256WorkBytes]
  · simp [tls13KeySched256Abi, NativeAbi.ofArgs, tls13KeySched256WorkBytes,
      maxNativeArenaBytes, h0, h1, h2]

theorem tls13KeySched256_x64_sound {ins : NativeInputs}
    (hdom : tls13KeySched256Dom ins = true) {obs : NativeObs}
    (hrun : tls13KeySched256X64Real.image.Returns byteSem "tls13_key_schedule_sha256"
      tls13KeySched256Abi ins obs) :
    tls13KeySched256Post ins obs :=
  tls13KeySched256_realized_sound tls13KeySched256X64Real (by decide) hdom hrun

theorem tls13KeySched256_x64_exists_returns {ecdhe32 chSh32 chSf32 : List UInt8}
    (h0 : ecdhe32.length = 32) (h1 : chSh32.length = 32) (h2 : chSf32.length = 32) :
    ∃ obs,
      tls13KeySched256X64Real.image.Returns byteSem "tls13_key_schedule_sha256"
        tls13KeySched256Abi #[ecdhe32, chSh32, chSf32] obs ∧
      tls13KeySched256Post #[ecdhe32, chSh32, chSf32] obs :=
  CodeImage.exists_returns_of_spec
    (tls13KeySched256X64Real.lift (by decide) tls13KeySched256_callSpec)
    (tls13KeySched256Dom_of_len h0 h1 h2)

theorem tls13KeySched256_x64_consistent {ecdhe32 chSh32 chSf32 : List UInt8}
    (h0 : ecdhe32.length = 32) (h1 : chSh32.length = 32) (h2 : chSf32.length = 32) :
    ¬ QbeCallSpec tls13KeySched256Unit "tls13_key_schedule_sha256" tls13KeySched256Abi
        tls13KeySched256Dom (fun _ _ => False) :=
  fun h => CodeImage.domOk_not_spec_false (tls13KeySched256Dom_of_len h0 h1 h2)
    (tls13KeySched256X64Real.lift (by decide) h)

/-! ## 2. Strict `<= std3` Kernel Axiom Audit -/

#assert_std3 tls13KeySched256X64Cert
#assert_std3 tls13KeySched256X64Img.valid
#assert_std3 tls13KeySched256X64Img.chain
#assert_std3 tls13KeySched256X64Img.loaded
#assert_std3 tls13KeySched256X64_abiClean
#assert_std3 tls13KeySched256X64_noBareRelLabel
#assert_std3 tls13KeySched256X64Real
#assert_std3 tls13KeySched256_x64_sound
#assert_std3 tls13KeySched256_x64_exists_returns
#assert_std3 tls13KeySched256_x64_consistent

end LeanQbeTest.T.BoringSslTls13Ks256X64Test
