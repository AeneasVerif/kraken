/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.LratBytes
import LeanQbe.T.Arm64.Examples.NativeLratBytes
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.LratBytes
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End 4-Chunk AArch64 `ImageCheck` Test on Full RAT `LratBytes` (`Arm64ChunkedImageTest`)

Exercises the full sharded AArch64 validator (`arm64_meta_shard`, `arm64_img_meta`,
`arm64_encode_shard` over `ImageLit.encodeCodeSlice`, `arm64_img_lit`, `arm64_walk_shard`,
`arm64_chain_image` using `compileModule_labelsUnique`) on `Arm64.LratBytes.lratCert` partitioned
into `K = 4` chunks via `chunksCode_append` (zero `take`/`drop`), proving:
1. `HostsImage lratChunkLit.image lratCert.code (imageHostOf lratChunkLit.core)` (`0` `hbuild`).
2. `lratChunkReal : Realization byteSem lratUnit` (`0` `hbuild`, `abiClean` checked).
3. Differential match `lratChunkLit.textNat = NativeLratBytes.lratImg.textNat`.
4. `#assert_std3` on every headline theorem (`≤ std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Arm64ChunkedImageTest

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Native.LratBytes
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native
open LeanQbe.T.Arm64.LratBytes

private noncomputable def segs0 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [LeanQbe.T.Arm64.LratBytesS.cert0]
private noncomputable def segs1 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [LeanQbe.T.Arm64.LratBytesS.cert1]
private noncomputable def segs2 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [LeanQbe.T.Arm64.LratBytesS.cert2]
private noncomputable def segs3 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [LeanQbe.T.Arm64.LratBytesS.cert3]

private noncomputable def ds0 : Kraken.AArch64.Program := chunksCode (SegChunks.allChunks segs0)
private noncomputable def ds1 : Kraken.AArch64.Program := chunksCode (SegChunks.allChunks segs1)
private noncomputable def ds2 : Kraken.AArch64.Program := chunksCode (SegChunks.allChunks segs2)
private noncomputable def ds3 : Kraken.AArch64.Program := chunksCode (SegChunks.allChunks segs3)

private theorem lratSegs_eq :
    lratSegs = segs0 ++ (segs1 ++ (segs2 ++ segs3)) := rfl

private theorem lratCode_eq_flatten :
    lratCert.code = [ds0, ds1, ds2, ds3].flatten := by
  change chunksCode (SegChunks.allChunks lratSegs) = ds0 ++ (ds1 ++ (ds2 ++ (ds3 ++ [])))
  rw [lratSegs_eq]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    ds0, ds1, ds2, ds3, List.append_nil]

private theorem lratCode_unique : ∀ (i j : Nat) (l : String),
    lratCert.code[i]? = some (.label l) →
    lratCert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts lratCert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    lratCert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

arm64_meta_shard sk0 := ds0
arm64_meta_shard sk1 := ds1
arm64_meta_shard sk2 := ds2
arm64_meta_shard sk3 := ds3

arm64_img_meta lratMeta := [sk0, sk1, sk2, sk3] exports ["lrat_check_bytes"] allowDup

arm64_encode_shard enc0 := ds0 from lratMeta at 0
arm64_encode_shard enc1 := ds1 from lratMeta at 1
arm64_encode_shard enc2 := ds2 from lratMeta at 2
arm64_encode_shard enc3 := ds3 from lratMeta at 3

arm64_img_lit lratChunkLit := lratMeta
  with [enc0, enc1, enc2, enc3]
  exports ["lrat_check_bytes"]

arm64_walk_shard wk0 := ds0 on lratChunkLit using lratMeta at 0
arm64_walk_shard wk1 := ds1 on lratChunkLit using lratMeta at 1
arm64_walk_shard wk2 := ds2 on lratChunkLit using lratMeta at 2
arm64_walk_shard wk3 := ds3 on lratChunkLit using lratMeta at 3

arm64_chain_image lratChunkLit := lratCert.code
  from [ds0, ds1, ds2, ds3]
  with [wk0, wk1, wk2, wk3]
  unique lratCode_unique
  proof lratCode_eq_flatten

/-- Closed `HostsImage` proof (`0` `hbuild`) assembled from `K = 4` AArch64 shards. -/
theorem lratChunk_hosts :
    HostsImage lratChunkLit.image lratCert.code (imageHostOf lratChunkLit.core) :=
  lratChunkLit.hosts

/-- Closed host-free AArch64 `Realization byteSem lratUnit` (`0` `hbuild`, `abiClean`) from the
4-chunk path. -/
noncomputable def lratChunkReal : Realization byteSem lratUnit :=
  realizeLinked lratUnit lratCert (by decide)
    lratChunkLit.image ["lrat_check_bytes"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat lratChunkLit.core))
    (imageHostOf lratChunkLit.core) lratChunk_hosts
    LeanQbe.T.Arm64.Examples.NativeLratBytes.lrat_abiClean
    (fun _ _ => by rw [imageHostOf_prog]; t_kernel_rfl)

/-- Closed host-free `CodeImage.Spec` (`byteSem`) for `lrat_check_bytes` from the 4-chunk
AArch64 realization. -/
theorem lratChunk_spec (workLen : Nat := 512) :
    lratChunkLit.image.Spec byteSem (lratDom workLen) "lrat_check_bytes"
      (lratAbi workLen) lratPost :=
  lratChunkReal.lift List.mem_cons_self (lrat_callSpec workLen)

/-- Non-vacuity / consistency on the 4-chunk AArch64 realization. -/
theorem lratChunk_consistent :
    ¬ QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi 512) (lratDom 512) (fun _ _ => False) := by
  intro h
  have hfn : "lrat_check_bytes" ∈ lratChunkLit.image.entries.map Prod.fst ∨
      "lrat_check_bytes" ∈ lratChunkReal.exports := Or.inr List.mem_cons_self
  rcases hfn with _ | hmem
  · exact CodeImage.domOk_not_spec_false lratDom_nvAccept (lratChunkReal.lift List.mem_cons_self h)
  · exact CodeImage.domOk_not_spec_false lratDom_nvAccept (lratChunkReal.lift hmem h)

/-- The 4-chunk computable literal matches the single-shot literal bit-for-bit. -/
theorem lratChunk_text_eq :
    lratChunkLit.textNat = LeanQbe.T.Arm64.Examples.NativeLratBytes.lratImg.textNat := rfl

theorem lratChunk_valid_entry :
    lratChunkLit.image.hasValidEntry "lrat_check_bytes" = true :=
  checkImageCore_hasValidEntry lratChunkLit.core (by decide)

#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.ImageLit.walk_of_chain
#assert_std3 lratChunkLit.metaOk
#assert_std3 lratChunkLit.core
#assert_std3 lratChunkLit.loaded
#assert_std3 lratChunkLit.hosts
#assert_std3 lratChunk_hosts
#assert_std3 lratChunkReal
#assert_std3 lratChunk_spec
#assert_std3 lratChunk_consistent
#assert_std3 lratChunk_text_eq
#assert_std3 lratChunk_valid_entry

end LeanQbeTest.T.Arm64ChunkedImageTest
