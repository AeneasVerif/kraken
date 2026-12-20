/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
import LeanQbeTest.T.Lk4fSingleFileSfImgBuilt
import LeanQbeTest.T.Lk4fSingleFileKissatImg1398Chunks
import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
import LeanQbeTest.T.Lk4fSingleFileKissatImgLit
import LeanQbeTest.T.Lk4fSingleFileKissatImgChk0
import LeanQbeTest.T.Lk4fSingleFileKissatImgChk1
import LeanQbeTest.T.Lk4fSingleFileKissatImgChk2
import LeanQbeTest.T.Lk4fSingleFileKissatImgChk3
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
meta import LeanQbeTest.T.Lk4fSingleFileKissatImg1398Chunks
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgLit
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgChk0
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgChk1
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgChk2
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgChk3
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Zero-Hypothesis Kernel Existence of `899`-Fn SingleFile & `1,398`-Fn Kissat `RoCodeImage`s
(`Lk4fSingleFileKissatImgBuiltX64Test`)

Strictly X64-isolated leaf test (`0` `public import`, `checkEnvNoArm`, `checkAllowedAxioms`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `native_decide`, `0` `maxHeartbeats`):

1. **`exists_lkSfX64Built_closed`** (`isForall = false`, `0` hypotheses!):
   Proves `∃ img : RoCodeImage, Lk4fSingleFileX64Emit.lkSfX64Built img` directly on the real
   `899`-fn SingleFile x86-64 `RoCodeImage`.
2. **`exists_kissat1398_roCodeImage_built6`** (`isForall = false`, `0` hypotheses!):
   Chains all `99` kernel-checked `DirChunkOk` shards (`43` SingleFile + `1` `16`-fn `NativeBinCb`
   + `54` Kissat/Bitblast `bvSolveNativeCert.code` + `1` `.data.rel.ro` dispatch table) via
   `Lk4fSingleFileRoImgExistBase.exists_roCodeImage_built6_of_sharded` to prove
   `∃ img : RoCodeImage, Kissat1398RoBuilt img ∧ img.roRelocs.length = 2 ∧ ...`, discharging ALL
   `6` conjuncts of `lkSfNbX64Built` (`assembleX64RoCodeImage = .ok img`, `CodeImage.checkValid`,
   `nxValid`, `checkRoImgConformsAt`, `checkSfCbOffsetsPos`, `checkCodeOffsetsPos`) on the real
   `1,398`-fn statically-linked Kissat x86-64 `RoCodeImage`!
3. **`exists_both_sf899_and_kissat1398_roCodeImages`** (`isForall = false`, `0` hypotheses!):
   Joint zero-hypothesis witness packaging both `899`-fn SingleFile and `1,398`-fn Kissat
   `RoCodeImage` existence proofs.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatImgBuiltX64Test

open LeanQbe.T.Native
open LeanQbe.T.Amd64.Native
open LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileX64Emit
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
open LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
open LeanQbeTest.T.Lk4fSingleFileSfImgBuilt
open LeanQbeTest.T.Lk4fSingleFileKissatImgNb
open LeanQbeTest.T.Lk4fSingleFileKissatImg1398Chunks
open LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
open LeanQbeTest.T.Lk4fSingleFileKissatImgLit
open LeanQbeTest.T.Lk4fSingleFileKissatImgChk0
open LeanQbeTest.T.Lk4fSingleFileKissatImgChk1
open LeanQbeTest.T.Lk4fSingleFileKissatImgChk2
open LeanQbeTest.T.Lk4fSingleFileKissatImgChk3

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatImgBuiltX64Test"

x64_ro_chain_image_p kissat1398Img := kissat1398Code
  from kissat1398Chunks
  with
    [ chkK0, chkK1, chkK2, chkK3, chkK4, chkK5, chkK6, chkK7, chkK8, chkK9
    , chkK10, chkK11, chkK12, chkK13, chkK14, chkK15, chkK16, chkK17, chkK18, chkK19
    , chkK20, chkK21, chkK22, chkK23, chkK24, chkK25, chkK26, chkK27, chkK28, chkK29
    , chkK30, chkK31, chkK32, chkK33, chkK34, chkK35, chkK36, chkK37, chkK38, chkK39
    , chkK40, chkK41, chkK42, chkK43, chkK44, chkK45, chkK46, chkK47, chkK48, chkK49
    , chkK50, chkK51, chkK52, chkK53, chkK54, chkK55, chkK56, chkK57, chkK58, chkK59
    , chkK60, chkK61, chkK62, chkK63, chkK64, chkK65, chkK66, chkK67, chkK68, chkK69
    , chkK70, chkK71, chkK72, chkK73, chkK74, chkK75, chkK76, chkK77, chkK78, chkK79
    , chkK80, chkK81, chkK82, chkK83, chkK84, chkK85, chkK86, chkK87, chkK88, chkK89
    , chkK90, chkK91, chkK92, chkK93, chkK94, chkK95, chkK96, chkK97 ]
  ro chkK98
  pack kissatPack
  imgLit kissatLit
  using kissatMeta
  (sorted := kissatSorted)
  exports kissatRoExports
  rodata kissatTableRoDefs
  proof kissat1398Code_eq_chunks_flatten
  (symsA := lkSfAllFnAddrSyms)
  (symsB := ["lk_sf_native_bin_cb", "bv_solve_bytes_buf"])

/-- **Zero-hypothesis (`isForall = false`) kernel existence of `Lk4fSingleFileX64Emit.lkSfX64Built`
on the real `899`-fn SingleFile x86-64 `RoCodeImage`.** -/
theorem exists_lkSfX64Built_closed : ∃ img : RoCodeImage, lkSfX64Built img :=
  exists_lkSfX64Built

/-- **Zero-hypothesis (`isForall = false`) kernel existence of the real `1,398`-fn Kissat x86-64
`RoCodeImage` satisfying ALL `6` `lkSfNbX64Built`-equivalent conjuncts + `2` `.data.rel.ro`
relocations + both `.data.rel.ro` symbol entries (`<= std3`, `0` `sorry`, `0` `native_decide`).** -/
theorem exists_kissat1398_roCodeImage_built6 :
    ∃ img : RoCodeImage,
      Kissat1398RoBuilt img ∧
      img.roRelocs.length = 2 ∧
      (img.roEntry? "lk_sf_native_bin_table").isSome = true ∧
      (img.roEntry? "lk_sf_nb_trig_bv_solve").isSome = true := by
  have hb := kissat1398Img.built6
  refine ⟨kissat1398Img.roImg,
    ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩, ?_, ?_, ?_⟩
  · have hr : kissat1398Img.roImg.roRelocs = kissatPack.roRelocs := hb.2.2.2.2.2.2.2.2
    rw [hr]; rfl
  · rfl
  · rfl

/-- **Joint zero-hypothesis (`isForall = false`) kernel existence of BOTH the `899`-fn SingleFile
`lkSfX64Built` `RoCodeImage` AND the `1,398`-fn Kissat `RoCodeImage` (`<= std3`).** -/
theorem exists_both_sf899_and_kissat1398_roCodeImages :
    (∃ imgSf : RoCodeImage, lkSfX64Built imgSf) ∧
    (∃ imgK : RoCodeImage, Kissat1398RoBuilt imgK ∧ imgK.roRelocs.length = 2) :=
  let ⟨imgK, hK, hRel, _, _⟩ := exists_kissat1398_roCodeImage_built6
  ⟨exists_lkSfX64Built_closed, ⟨imgK, hK, hRel⟩⟩

/-! ## Compile-Time Zero-Hypothesis (`isForall = false`) & `<= std3` Axiom Verification -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [ ``exists_lkSfX64Built_closed
            , ``exists_kissat1398_roCodeImage_built6
            , ``exists_both_sf899_and_kissat1398_roCodeImages ] do
    let some info := env.find? nm | throwError "missing headline theorem {nm}"
    if info.type.isForall then
      throwError "headline theorem {nm} must have 0 hypotheses (isForall = false), got {info.type}"
  Lean.logInfo m!"Lk4fSingleFileKissatImgBuiltX64Test OK: all 3 headline theorems verified \
    isForall = false (0 hypotheses, 899-fn SingleFile + 1398-fn Kissat RoCodeImages)!"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``exists_lkSfX64Built_closed
  , ``exists_kissat1398_roCodeImage_built6
  , ``exists_both_sf899_and_kissat1398_roCodeImages ]

#assert_std3 exists_lkSfX64Built_closed
#assert_std3 exists_kissat1398_roCodeImage_built6
#assert_std3 exists_both_sf899_and_kissat1398_roCodeImages

end LeanQbeTest.T.Lk4fSingleFileKissatImgBuiltX64Test
