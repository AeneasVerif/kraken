/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.ChaChaPoly.Cert
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Crypto.ChaChaPoly.Cert
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Native.Std3Guard

/-!
# Sharded Host-Free AArch64 `Realization byteSem` of `chaChaPolyUnit` (`Arm64Cert.lean`)

Compiles all 16 functions of `chaChaPolyUnit.mod` to AArch64 (`MUL+UMULH`/`ADCS` Poly1305 +
`ROR`/`EOR` ChaCha20 + `CSEL` branchless `ct_eq16`/`ct_mask_bytes`) via 4-chunk `linked_seg_cert!`
and certifies the raw position-independent AArch64 machine image via 4-shard `arm64_chain_image`
under host-free `Arm64.Native.byteSem` (`0` build hypotheses, `abiClean = true`, `<= std3`).

Uses Lean 4 private `import` for `Arm64`/`Kraken.AArch64` so `ChaChaPolyTest.lean` can import both
`X64Cert` and `Arm64Cert` in a single file with zero root-namespace collision!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.ChaChaPoly.Arm64Cert

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.ChaChaPoly
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

open scoped LeanQbe.T in
linked_seg_cert! chaChaPolyArm64Cert
  armTarget armLayout armLegalTarget armLabelClean chaChaPolyUnit.mod
  (hints := live) (chunkSize := 4)

private noncomputable def cs0 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨chaChaPolyArm64Cert.aux.c0_ext, chaChaPolyArm64Cert.aux.c0_fns,
      chaChaPolyArm64Cert.aux.c0_hints, 2048, chaChaPolyArm64Cert.aux.c0_compiled⟩ ]

private noncomputable def cs1 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨chaChaPolyArm64Cert.aux.c1_ext, chaChaPolyArm64Cert.aux.c1_fns,
      chaChaPolyArm64Cert.aux.c1_hints, 2048, chaChaPolyArm64Cert.aux.c1_compiled⟩ ]

private noncomputable def cs2 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨chaChaPolyArm64Cert.aux.c2_ext, chaChaPolyArm64Cert.aux.c2_fns,
      chaChaPolyArm64Cert.aux.c2_hints, 2048, chaChaPolyArm64Cert.aux.c2_compiled⟩ ]

private noncomputable def cs3 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨chaChaPolyArm64Cert.aux.c3_ext, chaChaPolyArm64Cert.aux.c3_fns,
      chaChaPolyArm64Cert.aux.c3_hints, 2048, chaChaPolyArm64Cert.aux.c3_compiled⟩ ]

private noncomputable def ds0 : Kraken.AArch64.Program := chunksCode cs0
private noncomputable def ds1 : Kraken.AArch64.Program := chunksCode cs1
private noncomputable def ds2 : Kraken.AArch64.Program := chunksCode cs2
private noncomputable def ds3 : Kraken.AArch64.Program := chunksCode cs3

private theorem chaChaPolyArm64Chunks_eq :
    chaChaPolyArm64Cert.chunks = cs0 ++ (cs1 ++ (cs2 ++ cs3)) := rfl

private theorem chaChaPolyArm64Code_eq_flatten :
    chaChaPolyArm64Cert.code = [ds0, ds1, ds2, ds3].flatten := by
  change chunksCode chaChaPolyArm64Cert.chunks = ds0 ++ (ds1 ++ (ds2 ++ (ds3 ++ [])))
  rw [chaChaPolyArm64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append]
  simp only [ds0, ds1, ds2, ds3, List.append_nil]

private theorem chaChaPolyArm64Code_unique : ∀ (i j : Nat) (l : String),
    chaChaPolyArm64Cert.code[i]? = some (.label l) →
    chaChaPolyArm64Cert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts chaChaPolyArm64Cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    chaChaPolyArm64Cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

arm64_meta_shard sk0 := ds0
arm64_meta_shard sk1 := ds1
arm64_meta_shard sk2 := ds2
arm64_meta_shard sk3 := ds3

arm64_img_meta chaChaPolyArm64Meta := [sk0, sk1, sk2, sk3]
  exports ["poly1305_mac", "chacha20_xor",
           "aead_chacha20_poly1305_seal", "aead_chacha20_poly1305_open"]
  allowDup

arm64_encode_shard enc0 := ds0 from chaChaPolyArm64Meta at 0
arm64_encode_shard enc1 := ds1 from chaChaPolyArm64Meta at 1
arm64_encode_shard enc2 := ds2 from chaChaPolyArm64Meta at 2
arm64_encode_shard enc3 := ds3 from chaChaPolyArm64Meta at 3

arm64_img_lit chaChaPolyArm64Lit := chaChaPolyArm64Meta
  with [enc0, enc1, enc2, enc3]
  exports ["poly1305_mac", "chacha20_xor",
           "aead_chacha20_poly1305_seal", "aead_chacha20_poly1305_open"]

arm64_walk_shard wk0 := ds0 on chaChaPolyArm64Lit using chaChaPolyArm64Meta at 0
arm64_walk_shard wk1 := ds1 on chaChaPolyArm64Lit using chaChaPolyArm64Meta at 1
arm64_walk_shard wk2 := ds2 on chaChaPolyArm64Lit using chaChaPolyArm64Meta at 2
arm64_walk_shard wk3 := ds3 on chaChaPolyArm64Lit using chaChaPolyArm64Meta at 3

arm64_chain_image chaChaPolyArm64Lit := chaChaPolyArm64Cert.code
  from [ds0, ds1, ds2, ds3]
  with [wk0, wk1, wk2, wk3]
  unique chaChaPolyArm64Code_unique
  proof chaChaPolyArm64Code_eq_flatten

private theorem chaChaPolyArm64_abiClean : abiClean chaChaPolyArm64Cert.code = true := by
  t_kernel_rfl

/-- Pinned host-free AArch64 `byteSem` machine semantics re-exported behind private ISA import. -/
public noncomputable def arm64ByteSem : NativeSem :=
  LeanQbe.T.Arm64.Native.byteSem

/-- Verified computable AArch64 `CodeImage` containing raw `.text` machine bytes and entry offsets
for all 4 exported ChaCha20-Poly1305 entry points. -/
public def chaChaPolyArm64Image : CodeImage :=
  chaChaPolyArm64Lit.image

/-- Closed host-free AArch64 `Realization byteSem chaChaPolyUnit` (`<= std3`). -/
public noncomputable def chaChaPolyArm64Real : Realization arm64ByteSem chaChaPolyUnit :=
  realizeLinked chaChaPolyUnit chaChaPolyArm64Cert (by decide)
    chaChaPolyArm64Lit.image chaChaPolyExports
    (ImageOk.of_checkValidNat (checkImageCore_validNat chaChaPolyArm64Lit.core))
    (imageHostOf chaChaPolyArm64Lit.core) chaChaPolyArm64Lit.hosts
    chaChaPolyArm64_abiClean
    (fun _ _ => by rw [imageHostOf_prog]; t_kernel_rfl)

public theorem chaChaPolyArm64Real_image :
    chaChaPolyArm64Real.image = chaChaPolyArm64Image := by
  exact rfl

public theorem chaChaPolyArm64Real_arch : chaChaPolyArm64Real.image.arch = .aarch64 := by
  exact rfl

public theorem chaChaPolyArm64Real_exports :
    chaChaPolyArm64Real.exports = chaChaPolyExports := by
  exact rfl

#assert_std3 chaChaPolyArm64Lit.metaOk
#assert_std3 chaChaPolyArm64Lit.core
#assert_std3 chaChaPolyArm64Lit.loaded
#assert_std3 chaChaPolyArm64Lit.hosts
#assert_std3 chaChaPolyArm64_abiClean
#assert_std3 chaChaPolyArm64Real
#assert_std3 chaChaPolyArm64Real_image
#assert_std3 chaChaPolyArm64Real_arch
#assert_std3 chaChaPolyArm64Real_exports

end LeanQbeTest.T.ChaChaPoly.Arm64Cert
