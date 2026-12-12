/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Examples.Crypto.Tls13.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Crypto.Tls13.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed AAPCS64 AArch64 `byteSem` Realization for `tls13KeySched384Unit` (`SHA-384`)

Arch-isolated (`0` `Amd64` / `Kraken.X64` imports, strict `[M6]` private-import leaf test,
`<= std3`):
1. 4-shard `arm64_chain_image` certificate and
   `tls13KeySched384Arm64Real : Realization byteSem tls13KeySched384Unit`
   (`"tls13_key_schedule_sha384"`).
2. AArch64 `byteSem` soundness theorem `tls13KeySched384_arm64_sound`.
3. `#assert_std3` kernel environment guards across all AArch64 declarations.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13Ks384Arm64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Crypto.Tls13

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Kraken.X64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64Mods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64Mods.isEmpty then
    throwError "BoringSslTls13Ks384Arm64Test leaked x86-64 imports: {x64Mods.toList}"

/-! ## 1. `tls13KeySched384Unit` 4-Shard AAPCS64 Realization & Soundness -/

open scoped LeanQbe.T in
linked_seg_cert! tls13KeySched384Arm64Cert
  armTarget armLayout armLegalTarget armLabelClean tls13KeySched384Unit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

private noncomputable def ks384Cs0 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13KeySched384Arm64Cert.aux.c0_ext, tls13KeySched384Arm64Cert.aux.c0_fns,
      tls13KeySched384Arm64Cert.aux.c0_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c0_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c1_ext, tls13KeySched384Arm64Cert.aux.c1_fns,
      tls13KeySched384Arm64Cert.aux.c1_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c1_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c2_ext, tls13KeySched384Arm64Cert.aux.c2_fns,
      tls13KeySched384Arm64Cert.aux.c2_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c2_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c3_ext, tls13KeySched384Arm64Cert.aux.c3_fns,
      tls13KeySched384Arm64Cert.aux.c3_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c3_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c4_ext, tls13KeySched384Arm64Cert.aux.c4_fns,
      tls13KeySched384Arm64Cert.aux.c4_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c4_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c5_ext, tls13KeySched384Arm64Cert.aux.c5_fns,
      tls13KeySched384Arm64Cert.aux.c5_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c5_compiled⟩ ]

private noncomputable def ks384Cs1 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13KeySched384Arm64Cert.aux.c6_ext, tls13KeySched384Arm64Cert.aux.c6_fns,
      tls13KeySched384Arm64Cert.aux.c6_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c6_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c7_ext, tls13KeySched384Arm64Cert.aux.c7_fns,
      tls13KeySched384Arm64Cert.aux.c7_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c7_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c8_ext, tls13KeySched384Arm64Cert.aux.c8_fns,
      tls13KeySched384Arm64Cert.aux.c8_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c8_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c9_ext, tls13KeySched384Arm64Cert.aux.c9_fns,
      tls13KeySched384Arm64Cert.aux.c9_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c9_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c10_ext, tls13KeySched384Arm64Cert.aux.c10_fns,
      tls13KeySched384Arm64Cert.aux.c10_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c10_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c11_ext, tls13KeySched384Arm64Cert.aux.c11_fns,
      tls13KeySched384Arm64Cert.aux.c11_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c11_compiled⟩ ]

private noncomputable def ks384Cs2 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13KeySched384Arm64Cert.aux.c12_ext, tls13KeySched384Arm64Cert.aux.c12_fns,
      tls13KeySched384Arm64Cert.aux.c12_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c12_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c13_ext, tls13KeySched384Arm64Cert.aux.c13_fns,
      tls13KeySched384Arm64Cert.aux.c13_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c13_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c14_ext, tls13KeySched384Arm64Cert.aux.c14_fns,
      tls13KeySched384Arm64Cert.aux.c14_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c14_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c15_ext, tls13KeySched384Arm64Cert.aux.c15_fns,
      tls13KeySched384Arm64Cert.aux.c15_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c15_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c16_ext, tls13KeySched384Arm64Cert.aux.c16_fns,
      tls13KeySched384Arm64Cert.aux.c16_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c16_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c17_ext, tls13KeySched384Arm64Cert.aux.c17_fns,
      tls13KeySched384Arm64Cert.aux.c17_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c17_compiled⟩ ]

private noncomputable def ks384Cs3 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13KeySched384Arm64Cert.aux.c18_ext, tls13KeySched384Arm64Cert.aux.c18_fns,
      tls13KeySched384Arm64Cert.aux.c18_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c18_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c19_ext, tls13KeySched384Arm64Cert.aux.c19_fns,
      tls13KeySched384Arm64Cert.aux.c19_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c19_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c20_ext, tls13KeySched384Arm64Cert.aux.c20_fns,
      tls13KeySched384Arm64Cert.aux.c20_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c20_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c21_ext, tls13KeySched384Arm64Cert.aux.c21_fns,
      tls13KeySched384Arm64Cert.aux.c21_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c21_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c22_ext, tls13KeySched384Arm64Cert.aux.c22_fns,
      tls13KeySched384Arm64Cert.aux.c22_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c22_compiled⟩
  , ⟨tls13KeySched384Arm64Cert.aux.c23_ext, tls13KeySched384Arm64Cert.aux.c23_fns,
      tls13KeySched384Arm64Cert.aux.c23_hints, 4096,
      tls13KeySched384Arm64Cert.aux.c23_compiled⟩ ]

private noncomputable def ks384Ds0 : _root_.Program := chunksCode ks384Cs0
private noncomputable def ks384Ds1 : _root_.Program := chunksCode ks384Cs1
private noncomputable def ks384Ds2 : _root_.Program := chunksCode ks384Cs2
private noncomputable def ks384Ds3 : _root_.Program := chunksCode ks384Cs3

private theorem tls13KeySched384Arm64Chunks_eq :
    tls13KeySched384Arm64Cert.chunks = ks384Cs0 ++ (ks384Cs1 ++ (ks384Cs2 ++ ks384Cs3)) := rfl

private theorem tls13KeySched384Arm64Code_eq_flatten :
    tls13KeySched384Arm64Cert.code = [ks384Ds0, ks384Ds1, ks384Ds2, ks384Ds3].flatten := by
  change chunksCode tls13KeySched384Arm64Cert.chunks =
    ks384Ds0 ++ (ks384Ds1 ++ (ks384Ds2 ++ (ks384Ds3 ++ [])))
  rw [tls13KeySched384Arm64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append]
  simp only [ks384Ds0, ks384Ds1, ks384Ds2, ks384Ds3, List.append_nil]

private theorem tls13KeySched384Arm64Code_unique : ∀ (i j : Nat) (l : String),
    tls13KeySched384Arm64Cert.code[i]? = some (.label l) →
    tls13KeySched384Arm64Cert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts tls13KeySched384Arm64Cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    tls13KeySched384Arm64Cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

arm64_meta_shard ks384Sk0 := ks384Ds0
arm64_meta_shard ks384Sk1 := ks384Ds1
arm64_meta_shard ks384Sk2 := ks384Ds2
arm64_meta_shard ks384Sk3 := ks384Ds3

arm64_img_meta tls13KeySched384Arm64Meta := [ks384Sk0, ks384Sk1, ks384Sk2, ks384Sk3]
  exports ["tls13_key_schedule_sha384"]
  allowDup

arm64_encode_shard ks384Enc0 := ks384Ds0 from tls13KeySched384Arm64Meta at 0
arm64_encode_shard ks384Enc1 := ks384Ds1 from tls13KeySched384Arm64Meta at 1
arm64_encode_shard ks384Enc2 := ks384Ds2 from tls13KeySched384Arm64Meta at 2
arm64_encode_shard ks384Enc3 := ks384Ds3 from tls13KeySched384Arm64Meta at 3

arm64_img_lit tls13KeySched384Arm64Img := tls13KeySched384Arm64Meta
  with [ks384Enc0, ks384Enc1, ks384Enc2, ks384Enc3]
  exports ["tls13_key_schedule_sha384"]

arm64_walk_shard ks384Wk0 :=
  ks384Ds0 on tls13KeySched384Arm64Img using tls13KeySched384Arm64Meta at 0
arm64_walk_shard ks384Wk1 :=
  ks384Ds1 on tls13KeySched384Arm64Img using tls13KeySched384Arm64Meta at 1
arm64_walk_shard ks384Wk2 :=
  ks384Ds2 on tls13KeySched384Arm64Img using tls13KeySched384Arm64Meta at 2
arm64_walk_shard ks384Wk3 :=
  ks384Ds3 on tls13KeySched384Arm64Img using tls13KeySched384Arm64Meta at 3

arm64_chain_image tls13KeySched384Arm64Img := tls13KeySched384Arm64Cert.code
  from [ks384Ds0, ks384Ds1, ks384Ds2, ks384Ds3]
  with [ks384Wk0, ks384Wk1, ks384Wk2, ks384Wk3]
  unique tls13KeySched384Arm64Code_unique
  proof tls13KeySched384Arm64Code_eq_flatten

theorem tls13KeySched384Arm64_abiClean :
    abiClean tls13KeySched384Arm64Cert.code = true := by
  t_kernel_rfl

private theorem tls13KeySched384Arm64_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + tls13KeySched384Arm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf tls13KeySched384Arm64Img.core base).prog = true :=
  fun _ _ => by rw [imageHostOf_prog]; t_kernel_rfl

private noncomputable def tls13KeySched384Arm64RealRaw :
    Realization byteSem tls13KeySched384Unit :=
  realizeLinked tls13KeySched384Unit tls13KeySched384Arm64Cert (by decide)
    tls13KeySched384Arm64Img.image tls13KeySched384Exports
    (ImageOk.of_checkValidNat (checkImageCore_validNat tls13KeySched384Arm64Img.core))
    (imageHostOf tls13KeySched384Arm64Img.core) tls13KeySched384Arm64Img.hosts
    tls13KeySched384Arm64_abiClean tls13KeySched384Arm64_noLitAddr

private theorem tls13KeySched384Arm64Real_lift :
    ∀ {fn abi dom post}, fn ∈ tls13KeySched384Exports →
      QbeCallSpec tls13KeySched384Unit fn abi dom post →
      tls13KeySched384Arm64Img.image.Spec byteSem dom fn abi post :=
  tls13KeySched384Arm64RealRaw.lift

/-- Closed host-free AArch64 realization of `tls13KeySched384Unit` (`0` hyps, `<= std3`). -/
@[native_realization] noncomputable def tls13KeySched384Arm64Real :
    Realization byteSem tls13KeySched384Unit :=
  Realization.mk tls13KeySched384Arm64Img.image tls13KeySched384Exports
    tls13KeySched384Arm64Real_lift

theorem tls13KeySched384_arm64_sound {ins : NativeInputs}
    (hdom : tls13KeySched384Dom ins = true) {obs : NativeObs}
    (hrun : tls13KeySched384Arm64Real.image.Returns byteSem "tls13_key_schedule_sha384"
      tls13KeySched384Abi ins obs) :
    tls13KeySched384Post ins obs :=
  tls13KeySched384_realized_sound tls13KeySched384Arm64Real (by decide) hdom hrun

/-! ## 2. `#assert_std3` Kernel Environment Guards (`<= std3`) -/

#assert_std3 tls13KeySched384Arm64_abiClean
#assert_std3 tls13KeySched384Arm64Real
#assert_std3 tls13KeySched384_arm64_sound

end LeanQbeTest.T.BoringSslTls13Ks384Arm64Test
