/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.LratBytes
import LeanQbe.T.Amd64.Examples.NativeLratBytes
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSeg
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.LratBytes
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End 4-Chunk x86-64 `ImageCheck` Test on Full RAT `LratBytes` (`Amd64ChunkedImageTest`)

Exercises the full sharded x86-64 validator (`x64_sketch_shard`, `x64_img_meta` with
`sortSlices := 4`, `x64_encode_shard`, `x64_img_lit`, `x64_check_shard`, `x64_chain_image`)
on the `8`-chunk `Amd64.LratBytes.lratCert` partitioned into `K = 4` chunks via `chunksCode_append`
(zero `take`/`drop`), proving:
1. `HostsImage lratChunkImg lratCert.code lratChunkImg.hostOf` (`0` `hbuild`).
2. `lratChunkReal : Realization byteSem lratUnit` (`0` `hbuild`, `abiClean` checked).
3. Differential match `lratChunkImg.textNat = NativeLratBytes.lratImg.textNat`.
4. `#assert_std3` on every headline theorem (`≤ std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Amd64ChunkedImageTest

open Kraken
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Native.LratBytes
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.LratBytes

private noncomputable def cs0 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨lratCert.aux.c0_ext, lratCert.aux.c0_fns, lratCert.aux.c0_hints, 2048,
      lratCert.aux.c0_compiled⟩
  , ⟨lratCert.aux.c1_ext, lratCert.aux.c1_fns, lratCert.aux.c1_hints, 2048,
      lratCert.aux.c1_compiled⟩ ]

private noncomputable def cs1 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨lratCert.aux.c2_ext, lratCert.aux.c2_fns, lratCert.aux.c2_hints, 2048,
      lratCert.aux.c2_compiled⟩
  , ⟨lratCert.aux.c3_ext, lratCert.aux.c3_fns, lratCert.aux.c3_hints, 2048,
      lratCert.aux.c3_compiled⟩ ]

private noncomputable def cs2 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨lratCert.aux.c4_ext, lratCert.aux.c4_fns, lratCert.aux.c4_hints, 2048,
      lratCert.aux.c4_compiled⟩
  , ⟨lratCert.aux.c5_ext, lratCert.aux.c5_fns, lratCert.aux.c5_hints, 2048,
      lratCert.aux.c5_compiled⟩ ]

private noncomputable def cs3 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨lratCert.aux.c6_ext, lratCert.aux.c6_fns, lratCert.aux.c6_hints, 2048,
      lratCert.aux.c6_compiled⟩
  , ⟨lratCert.aux.c7_ext, lratCert.aux.c7_fns, lratCert.aux.c7_hints, 2048,
      lratCert.aux.c7_compiled⟩ ]

private noncomputable def ds0 : _root_.Program := chunksCode cs0
private noncomputable def ds1 : _root_.Program := chunksCode cs1
private noncomputable def ds2 : _root_.Program := chunksCode cs2
private noncomputable def ds3 : _root_.Program := chunksCode cs3

private theorem lratChunks_eq :
    lratCert.chunks = cs0 ++ (cs1 ++ (cs2 ++ cs3)) := rfl

private theorem lratCode_eq_flatten :
    lratCert.code = [ds0, ds1, ds2, ds3].flatten := by
  change chunksCode lratCert.chunks = ds0 ++ (ds1 ++ (ds2 ++ (ds3 ++ [])))
  rw [lratChunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append]
  simp only [ds0, ds1, ds2, ds3, List.append_nil]

x64_sketch_shard sk0 := ds0
x64_sketch_shard sk1 := ds1
x64_sketch_shard sk2 := ds2
x64_sketch_shard sk3 := ds3

x64_img_meta lratMeta := [sk0, sk1, sk2, sk3] exports ["lrat_check_bytes"] (sortSlices := 4)

x64_encode_shard enc0 := ds0 from lratMeta at 0
x64_encode_shard enc1 := ds1 from lratMeta at 1
x64_encode_shard enc2 := ds2 from lratMeta at 2
x64_encode_shard enc3 := ds3 from lratMeta at 3

x64_img_lit lratChunkImg := lratMeta
  with [enc0.rawNat, enc1.rawNat, enc2.rawNat, enc3.rawNat]
  exports ["lrat_check_bytes"]

x64_check_shard chk0 := ds0 with enc0 on lratChunkImg using lratMeta at 0
x64_check_shard chk1 := ds1 with enc1 on lratChunkImg using lratMeta at 1
x64_check_shard chk2 := ds2 with enc2 on lratChunkImg using lratMeta at 2
x64_check_shard chk3 := ds3 with enc3 on lratChunkImg using lratMeta at 3

x64_chain_image lratChunkImg := lratCert.code
  from [ds0, ds1, ds2, ds3]
  with [chk0, chk1, chk2, chk3]
  using lratMeta
  proof lratCode_eq_flatten

/-- Closed `HostsImage` proof (`0` `hbuild`) assembled from `K = 4` x86-64 shards. -/
theorem lratChunk_hosts :
    HostsImage lratChunkImg lratCert.code lratChunkImg.hostOf :=
  lratChunkImg.loaded

/-- Closed host-free x86-64 `Realization byteSem lratUnit` (`0` `hbuild`, `abiClean`) from the
4-chunk path. -/
noncomputable def lratChunkReal : Realization byteSem lratUnit :=
  realizeLinked lratUnit lratCert (Nat.le_refl _)
    lratChunkImg ["lrat_check_bytes"] (ImageOk.of_checkValidNat lratChunkImg.valid)
    lratChunkImg.hostOf lratChunk_hosts
    LeanQbe.T.Amd64.Examples.NativeLratBytes.lrat_abiClean
    (fun _ _ => by
      change noBareRelLabelProg lratCert.code = true
      t_kernel_rfl)

/-- Closed host-free `CodeImage.Spec` (`byteSem`) for `lrat_check_bytes` from the 4-chunk x86-64
realization. -/
theorem lratChunk_spec (workLen : Nat := 512) :
    lratChunkImg.Spec byteSem (lratDom workLen) "lrat_check_bytes"
      (lratAbi workLen) lratPost :=
  lratChunkReal.lift List.mem_cons_self (lrat_callSpec workLen)

/-- Non-vacuity / consistency on the 4-chunk x86-64 realization. -/
theorem lratChunk_consistent :
    ¬ QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi 512) (lratDom 512) (fun _ _ => False) := by
  intro h
  have hfn : "lrat_check_bytes" ∈ lratChunkReal.exports := List.mem_cons_self
  exact CodeImage.domOk_not_spec_false lratDom_nvAccept (lratChunkReal.lift hfn h)

/-- The 4-chunk computable literal matches the single-shot literal bit-for-bit. -/
theorem lratChunk_text_eq :
    lratChunkImg.textNat = LeanQbe.T.Amd64.Examples.NativeLratBytes.lratImg.textNat := rfl

theorem lratChunk_valid_entry :
    lratChunkImg.hasValidEntry "lrat_check_bytes" = true :=
  CodeImage.checkValidNat_hasValidEntry lratChunkImg.valid (by simp)

#assert_std3 LeanQbe.T.Amd64.AsmV2.ImageCheck.sortedFrom_add_of
#assert_std3 LeanQbe.T.Amd64.AsmV2.ImageCheck.checkDirs_acc
#assert_std3 LeanQbe.T.Amd64.AsmV2.ImageCheck.checkDirs_append_of
#assert_std3 LeanQbe.T.Amd64.AsmV2.ImageCheck.checkImage_hostsImage_of_chain
#assert_std3 lratMeta.sorted
#assert_std3 lratMeta.entriesOk
#assert_std3 lratMeta.entryNamesOk
#assert_std3 lratChunkImg.valid
#assert_std3 lratChunkImg.chain
#assert_std3 lratChunkImg.loaded
#assert_std3 lratChunk_hosts
#assert_std3 lratChunkReal
#assert_std3 lratChunk_spec
#assert_std3 lratChunk_consistent
#assert_std3 lratChunk_text_eq
#assert_std3 lratChunk_valid_entry

end LeanQbeTest.T.Amd64ChunkedImageTest
