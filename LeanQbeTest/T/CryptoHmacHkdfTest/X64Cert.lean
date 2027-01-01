/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
import LeanQbeTest.T.CryptoHmacHkdfTest.StageX64
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
meta import LeanQbe.T.Native.Std3Guard

/-!
# Sharded Host-Free x86-64 `Realization byteSem` of `hmacHkdfUnit` (`X64Cert.lean`)

Certifies the 4-chunk raw position-independent x86-64 machine image of `hmacHkdfUnit` via 4-shard
`x64_chain_image` under host-free `Amd64.Native.byteSem` (`abiClean = true`, `<= std3`), keeping
`Kraken.X64` module-private so `CryptoHmacHkdfTest` can pair `X64Cert` and `Arm64Cert`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CryptoHmacHkdfTest.X64Cert

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbeTest.T.CryptoHmacHkdfTest.StageX64

private noncomputable def cs0 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨hmacHkdfX64Cert.aux.c0_ext, hmacHkdfX64Cert.aux.c0_fns,
      hmacHkdfX64Cert.aux.c0_hints, 2048, hmacHkdfX64Cert.aux.c0_compiled⟩ ]

private noncomputable def cs1 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨hmacHkdfX64Cert.aux.c1_ext, hmacHkdfX64Cert.aux.c1_fns,
      hmacHkdfX64Cert.aux.c1_hints, 2048, hmacHkdfX64Cert.aux.c1_compiled⟩ ]

private noncomputable def cs2 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨hmacHkdfX64Cert.aux.c2_ext, hmacHkdfX64Cert.aux.c2_fns,
      hmacHkdfX64Cert.aux.c2_hints, 2048, hmacHkdfX64Cert.aux.c2_compiled⟩ ]

private noncomputable def cs3 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨hmacHkdfX64Cert.aux.c3_ext, hmacHkdfX64Cert.aux.c3_fns,
      hmacHkdfX64Cert.aux.c3_hints, 2048, hmacHkdfX64Cert.aux.c3_compiled⟩ ]

private noncomputable def ds0 : Kraken.X64.Program := chunksCode cs0
private noncomputable def ds1 : Kraken.X64.Program := chunksCode cs1
private noncomputable def ds2 : Kraken.X64.Program := chunksCode cs2
private noncomputable def ds3 : Kraken.X64.Program := chunksCode cs3

private theorem hmacHkdfX64Chunks_eq :
    hmacHkdfX64Cert.chunks = cs0 ++ (cs1 ++ (cs2 ++ cs3)) := rfl

private theorem hmacHkdfX64Code_eq_flatten :
    hmacHkdfX64Cert.code = [ds0, ds1, ds2, ds3].flatten := by
  change chunksCode hmacHkdfX64Cert.chunks = ds0 ++ (ds1 ++ (ds2 ++ (ds3 ++ [])))
  rw [hmacHkdfX64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append]
  simp only [ds0, ds1, ds2, ds3, List.append_nil]

x64_sketch_shard sk0 := ds0
x64_sketch_shard sk1 := ds1
x64_sketch_shard sk2 := ds2
x64_sketch_shard sk3 := ds3

x64_img_meta hmacHkdfX64Meta := [sk0, sk1, sk2, sk3]
  exports ["sha256_hash", "hmac_sha256", "hmac_sha256_verify",
           "hkdf_extract_sha256", "hkdf_expand_sha256"]
  (sortSlices := 4)

x64_encode_shard enc0 := ds0 from hmacHkdfX64Meta at 0
x64_encode_shard enc1 := ds1 from hmacHkdfX64Meta at 1
x64_encode_shard enc2 := ds2 from hmacHkdfX64Meta at 2
x64_encode_shard enc3 := ds3 from hmacHkdfX64Meta at 3

x64_img_lit hmacHkdfX64Lit := hmacHkdfX64Meta
  with [enc0.rawNat, enc1.rawNat, enc2.rawNat, enc3.rawNat]
  exports ["sha256_hash", "hmac_sha256", "hmac_sha256_verify",
           "hkdf_extract_sha256", "hkdf_expand_sha256"]

x64_check_shard chk0 := ds0 with enc0 on hmacHkdfX64Lit using hmacHkdfX64Meta at 0
x64_check_shard chk1 := ds1 with enc1 on hmacHkdfX64Lit using hmacHkdfX64Meta at 1
x64_check_shard chk2 := ds2 with enc2 on hmacHkdfX64Lit using hmacHkdfX64Meta at 2
x64_check_shard chk3 := ds3 with enc3 on hmacHkdfX64Lit using hmacHkdfX64Meta at 3

x64_chain_image hmacHkdfX64Lit := hmacHkdfX64Cert.code
  from [ds0, ds1, ds2, ds3]
  with [chk0, chk1, chk2, chk3]
  using hmacHkdfX64Meta
  proof hmacHkdfX64Code_eq_flatten

private theorem hmacHkdfX64_abiClean : abiClean hmacHkdfX64Cert.code = true := by
  t_kernel_rfl

public noncomputable def x64ByteSem : NativeSem :=
  LeanQbe.T.Amd64.Native.byteSem

public def hmacHkdfX64Image : CodeImage :=
  hmacHkdfX64Lit

private noncomputable def hmacHkdfX64RealRaw : Realization x64ByteSem hmacHkdfUnit :=
  realizeLinked hmacHkdfUnit hmacHkdfX64Cert (by decide)
    hmacHkdfX64Lit hmacHkdfExports
    (ImageOk.of_checkValidNat hmacHkdfX64Lit.valid)
    hmacHkdfX64Lit.hostOf hmacHkdfX64Lit.loaded
    hmacHkdfX64_abiClean
    (fun _ _ => by
      change noBareRelLabelProg hmacHkdfX64Cert.code = true
      t_kernel_rfl)

public theorem hmacHkdfX64Real_lift :
    ∀ {fn abi dom post}, fn ∈ hmacHkdfExports →
      QbeCallSpec hmacHkdfUnit fn abi dom post →
      hmacHkdfX64Image.Spec x64ByteSem dom fn abi post :=
  hmacHkdfX64RealRaw.lift

@[expose] public def hmacHkdfX64Real : Realization x64ByteSem hmacHkdfUnit :=
  Realization.mk hmacHkdfX64Image hmacHkdfExports hmacHkdfX64Real_lift

public theorem hmacHkdfX64Real_image : hmacHkdfX64Real.image = hmacHkdfX64Image := by
  unfold hmacHkdfX64Real; rfl

public theorem hmacHkdfX64Real_arch : hmacHkdfX64Real.image.arch = .x86_64 := by
  unfold hmacHkdfX64Real hmacHkdfX64Image; rfl

public theorem hmacHkdfX64Real_exports : hmacHkdfX64Real.exports = hmacHkdfExports := by
  unfold hmacHkdfX64Real; rfl

#assert_std3 x64ByteSem
#assert_std3 hmacHkdfX64Real
#assert_std3 hmacHkdfX64Real_lift
#assert_std3 hmacHkdfX64Real_image
#assert_std3 hmacHkdfX64Real_arch
#assert_std3 hmacHkdfX64Real_exports

end LeanQbeTest.T.CryptoHmacHkdfTest.X64Cert
