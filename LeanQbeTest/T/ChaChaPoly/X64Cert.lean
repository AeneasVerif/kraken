/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.ChaChaPoly.Cert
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
meta import LeanQbe.T.Examples.Crypto.ChaChaPoly.Cert
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Native.Std3Guard

/-!
# Sharded Host-Free x86-64 `Realization byteSem` of `chaChaPolyUnit` (`X64Cert.lean`)

Compiles all 16 functions of `chaChaPolyUnit.mod` to x86-64 (`mulx`/`adcx` Poly1305 + `rol`/`xor`
ChaCha20 + `cmove` branchless `ct_eq16`/`ct_mask_bytes`) via 4-chunk `linked_seg_cert!` and
certifies the raw position-independent x86-64 machine image via 4-shard `x64_chain_image` under
host-free `Amd64.Native.byteSem` (`0` build hypotheses, `abiClean = true`, `<= std3`).

Uses Lean 4 private `import` for `Amd64`/`Kraken.X64` so `ChaChaPolyTest.lean` can import both
`X64Cert` and `Arm64Cert` in a single file with zero root-namespace collision!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.ChaChaPoly.X64Cert

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.ChaChaPoly
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

open scoped LeanQbe.T in
linked_seg_cert! chaChaPolyX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean chaChaPolyUnit.mod
  (hints := live) (chunkSize := 4)

private noncomputable def cs0 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨chaChaPolyX64Cert.aux.c0_ext, chaChaPolyX64Cert.aux.c0_fns,
      chaChaPolyX64Cert.aux.c0_hints, 2048, chaChaPolyX64Cert.aux.c0_compiled⟩ ]

private noncomputable def cs1 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨chaChaPolyX64Cert.aux.c1_ext, chaChaPolyX64Cert.aux.c1_fns,
      chaChaPolyX64Cert.aux.c1_hints, 2048, chaChaPolyX64Cert.aux.c1_compiled⟩ ]

private noncomputable def cs2 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨chaChaPolyX64Cert.aux.c2_ext, chaChaPolyX64Cert.aux.c2_fns,
      chaChaPolyX64Cert.aux.c2_hints, 2048, chaChaPolyX64Cert.aux.c2_compiled⟩ ]

private noncomputable def cs3 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨chaChaPolyX64Cert.aux.c3_ext, chaChaPolyX64Cert.aux.c3_fns,
      chaChaPolyX64Cert.aux.c3_hints, 2048, chaChaPolyX64Cert.aux.c3_compiled⟩ ]

private noncomputable def ds0 : Kraken.X64.Program := chunksCode cs0
private noncomputable def ds1 : Kraken.X64.Program := chunksCode cs1
private noncomputable def ds2 : Kraken.X64.Program := chunksCode cs2
private noncomputable def ds3 : Kraken.X64.Program := chunksCode cs3

private theorem chaChaPolyX64Chunks_eq :
    chaChaPolyX64Cert.chunks = cs0 ++ (cs1 ++ (cs2 ++ cs3)) := rfl

private theorem chaChaPolyX64Code_eq_flatten :
    chaChaPolyX64Cert.code = [ds0, ds1, ds2, ds3].flatten := by
  change chunksCode chaChaPolyX64Cert.chunks = ds0 ++ (ds1 ++ (ds2 ++ (ds3 ++ [])))
  rw [chaChaPolyX64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append]
  simp only [ds0, ds1, ds2, ds3, List.append_nil]

x64_sketch_shard sk0 := ds0
x64_sketch_shard sk1 := ds1
x64_sketch_shard sk2 := ds2
x64_sketch_shard sk3 := ds3

x64_img_meta chaChaPolyX64Meta := [sk0, sk1, sk2, sk3]
  exports ["poly1305_mac", "chacha20_xor",
           "aead_chacha20_poly1305_seal", "aead_chacha20_poly1305_open"]
  (sortSlices := 4)

x64_encode_shard enc0 := ds0 from chaChaPolyX64Meta at 0
x64_encode_shard enc1 := ds1 from chaChaPolyX64Meta at 1
x64_encode_shard enc2 := ds2 from chaChaPolyX64Meta at 2
x64_encode_shard enc3 := ds3 from chaChaPolyX64Meta at 3

x64_img_lit chaChaPolyX64Lit := chaChaPolyX64Meta
  with [enc0.rawNat, enc1.rawNat, enc2.rawNat, enc3.rawNat]
  exports ["poly1305_mac", "chacha20_xor",
           "aead_chacha20_poly1305_seal", "aead_chacha20_poly1305_open"]

x64_check_shard chk0 := ds0 with enc0 on chaChaPolyX64Lit using chaChaPolyX64Meta at 0
x64_check_shard chk1 := ds1 with enc1 on chaChaPolyX64Lit using chaChaPolyX64Meta at 1
x64_check_shard chk2 := ds2 with enc2 on chaChaPolyX64Lit using chaChaPolyX64Meta at 2
x64_check_shard chk3 := ds3 with enc3 on chaChaPolyX64Lit using chaChaPolyX64Meta at 3

x64_chain_image chaChaPolyX64Lit := chaChaPolyX64Cert.code
  from [ds0, ds1, ds2, ds3]
  with [chk0, chk1, chk2, chk3]
  using chaChaPolyX64Meta
  proof chaChaPolyX64Code_eq_flatten

private theorem chaChaPolyX64_abiClean : abiClean chaChaPolyX64Cert.code = true := by
  t_kernel_rfl

/-- Pinned host-free x86-64 `byteSem` machine semantics re-exported behind private ISA import. -/
public noncomputable def x64ByteSem : NativeSem :=
  LeanQbe.T.Amd64.Native.byteSem

/-- Verified computable x86-64 `CodeImage` containing raw `.text` machine bytes and entry offsets
for all 4 exported ChaCha20-Poly1305 entry points. -/
@[expose] public def chaChaPolyX64Image : CodeImage :=
  chaChaPolyX64Lit

/-- Closed host-free x86-64 `Realization byteSem chaChaPolyUnit` (`<= std3`). -/
public noncomputable def chaChaPolyX64Real : Realization x64ByteSem chaChaPolyUnit :=
  realizeLinked chaChaPolyUnit chaChaPolyX64Cert (by decide)
    chaChaPolyX64Lit chaChaPolyExports
    (ImageOk.of_checkValidNat chaChaPolyX64Lit.valid)
    chaChaPolyX64Lit.hostOf chaChaPolyX64Lit.loaded
    chaChaPolyX64_abiClean
    (fun _ _ => by
      change noBareRelLabelProg chaChaPolyX64Cert.code = true
      t_kernel_rfl)

public theorem chaChaPolyX64Real_image : chaChaPolyX64Real.image = chaChaPolyX64Image := by
  exact rfl

public theorem chaChaPolyX64Real_arch : chaChaPolyX64Real.image.arch = .x86_64 := by
  exact rfl

public theorem chaChaPolyX64Real_exports : chaChaPolyX64Real.exports = chaChaPolyExports := by
  exact rfl

#assert_std3 chaChaPolyX64Lit.valid
#assert_std3 chaChaPolyX64Lit.chain
#assert_std3 chaChaPolyX64Lit.loaded
#assert_std3 chaChaPolyX64_abiClean
#assert_std3 chaChaPolyX64Real
#assert_std3 chaChaPolyX64Real_image
#assert_std3 chaChaPolyX64Real_arch
#assert_std3 chaChaPolyX64Real_exports

end LeanQbeTest.T.ChaChaPoly.X64Cert
