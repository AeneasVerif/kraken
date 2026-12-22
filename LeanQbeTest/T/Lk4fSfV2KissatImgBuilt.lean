/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV2X64Emit
public import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
public import LeanQbeTest.T.Lk4fSfV2KissatImgLit
import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
import LeanQbeTest.T.Lk4fSfV2KissatImgChunks
import LeanQbeTest.T.Lk4fSfV2KissatImgEnc0
import LeanQbeTest.T.Lk4fSfV2KissatImgEnc1
import LeanQbeTest.T.Lk4fSfV2KissatImgEnc2
import LeanQbeTest.T.Lk4fSfV2KissatImgEnc3
import LeanQbeTest.T.Lk4fSfV2KissatImgChk0
import LeanQbeTest.T.Lk4fSfV2KissatImgChk1
import LeanQbeTest.T.Lk4fSfV2KissatImgChk2
import LeanQbeTest.T.Lk4fSfV2KissatImgChk3
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
meta import LeanQbeTest.T.Lk4fSfV2KissatImgChunks
meta import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
meta import LeanQbeTest.T.Lk4fSfV2KissatImgLit
meta import LeanQbeTest.T.Lk4fSfV2KissatImgEnc0
meta import LeanQbeTest.T.Lk4fSfV2KissatImgEnc1
meta import LeanQbeTest.T.Lk4fSfV2KissatImgEnc2
meta import LeanQbeTest.T.Lk4fSfV2KissatImgEnc3
meta import LeanQbeTest.T.Lk4fSfV2KissatImgChk0
meta import LeanQbeTest.T.Lk4fSfV2KissatImgChk1
meta import LeanQbeTest.T.Lk4fSfV2KissatImgChk2
meta import LeanQbeTest.T.Lk4fSfV2KissatImgChk3
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Closed Kernel-Verified `1,345`-Fn Option-B V2 Kissat `RoCodeImage` (`Lk4fSfV2KissatImgBuilt`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `sorry`, `0` `maxHeartbeats`:
chains all `95` kernel-checked `DirChunkOk` shards (`94` code + `1` `.rodata`/`.data.rel.ro`
containing BOTH baked-in `mv_kissat` `2018` B AND `lk_sf_native_bin_table` `[bvSolveVerifiedBin]`)
to export `lkSfV2KissatX64Img : RoCodeImage`, `lkSfV2KissatX64Img_built`, and the zero-hypothesis
(`isForall = false`) existence witness `exists_lkSfV2KissatX64_roCodeImage_built`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2KissatImgBuilt

open LeanQbe.T.Native
open LeanQbe.T.Amd64.Native
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
open LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
open LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgChunks
open LeanQbeTest.T.Lk4fSfV2KissatImgMeta
open LeanQbeTest.T.Lk4fSfV2KissatImgLit
open LeanQbeTest.T.Lk4fSfV2KissatImgChk0
open LeanQbeTest.T.Lk4fSfV2KissatImgChk1
open LeanQbeTest.T.Lk4fSfV2KissatImgChk2
open LeanQbeTest.T.Lk4fSfV2KissatImgChk3

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2KissatImgBuilt"

x64_ro_chain_image_p v2KissatImg := lkSfV2KissatAllX64Code
  from lkSfV2KissatX64Chunks
  with
    [ chkV2_0, chkV2_1, chkV2_2, chkV2_3, chkV2_4, chkV2_5, chkV2_6, chkV2_7, chkV2_8, chkV2_9
    , chkV2_10, chkV2_11, chkV2_12, chkV2_13, chkV2_14, chkV2_15, chkV2_16, chkV2_17, chkV2_18
    , chkV2_19, chkV2_20, chkV2_21, chkV2_22, chkV2_23, chkV2_24, chkV2_25, chkV2_26, chkV2_27
    , chkV2_28, chkV2_29, chkV2_30, chkV2_31, chkV2_32, chkV2_33, chkV2_34, chkV2_35, chkV2_36
    , chkV2_37, chkV2_38, chkV2_39, chkV2_40, chkV2_41, chkV2_42, chkV2_43, chkV2_44, chkV2_45
    , chkV2_46, chkV2_47, chkV2_48, chkV2_49, chkV2_50, chkV2_51, chkV2_52, chkV2_53, chkV2_54
    , chkV2_55, chkV2_56, chkV2_57, chkV2_58, chkV2_59, chkV2_60, chkV2_61, chkV2_62, chkV2_63
    , chkV2_64, chkV2_65, chkV2_66, chkV2_67, chkV2_68, chkV2_69, chkV2_70, chkV2_71, chkV2_72
    , chkV2_73, chkV2_74, chkV2_75, chkV2_76, chkV2_77, chkV2_78, chkV2_79, chkV2_80, chkV2_81
    , chkV2_82, chkV2_83, chkV2_84, chkV2_85, chkV2_86, chkV2_87, chkV2_88, chkV2_89, chkV2_90
    , chkV2_91, chkV2_92, chkV2_93 ]
  ro chkV2_94
  pack v2KissatPack
  imgLit v2KissatLit
  using v2KissatMeta
  (sorted := v2KissatSorted)
  exports lkSfV2RoExports
  rodata lkSfV2KissatRoDefs
  proof lkSfV2KissatAllX64Code_eq_chunks_flatten
  (symsA := lkSfV2AllFnAddrSyms)
  (symsB := lkSfV2ExtraCodeSyms)

public section

/-- Concrete kernel-verified `1,345`-fn Option-B V2 Kissat+ModeV+JIT x86-64 NX `RoCodeImage`. -/
noncomputable def lkSfV2KissatX64Img : RoCodeImage :=
  v2KissatImg.roImg

/-- All-6-conjuncts `lkSfV2KissatX64Built` proof on `lkSfV2KissatX64Img` (`<= std3`). -/
theorem lkSfV2KissatX64Img_built : lkSfV2KissatX64Built lkSfV2KissatX64Img :=
  let hb := v2KissatImg.built6
  ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩

/-- Exact `.data.rel.ro` relocation count (`2`) and `.rodata` symbol presence on
`lkSfV2KissatX64Img`. -/
theorem lkSfV2KissatX64Img_roMeta :
    lkSfV2KissatX64Img.roRelocs.length = 2 ∧
    (lkSfV2KissatX64Img.roEntry? "lk_sf_native_bin_table").isSome = true ∧
    (lkSfV2KissatX64Img.roEntry? "lk_sf_native_bin_count").isSome = true ∧
    (lkSfV2KissatX64Img.roEntry? "lk_sf_nb_trig_bv_solve").isSome = true ∧
    (lkSfV2KissatX64Img.roEntry? "lk_sf_v2_builtin_mv_bytes").isSome = true ∧
    (lkSfV2KissatX64Img.roEntry? "lk_sf_v2_builtin_mv_len_val").isSome = true := by
  have hb := v2KissatImg.built6
  have hr : lkSfV2KissatX64Img.roRelocs = v2KissatPack.roRelocs := hb.2.2.2.2.2.2.2.2
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [hr]; rfl

/-- Exact code/rodata/total byte size witnesses on `lkSfV2KissatX64Img`. -/
theorem lkSfV2KissatX64Img_size_eq :
    lkSfV2KissatX64Img.text.size = v2KissatLit.len ∧
    lkSfV2KissatX64Img.codeSize = v2KissatPack.codeSize ∧
    lkSfV2KissatX64Img.rodataOff = v2KissatPack.roStart := by
  have hb := v2KissatImg.built6
  exact ⟨hb.2.2.2.2.2.2.2.1, rfl, hb.2.2.2.2.2.2.1⟩

/-- **Zero-hypothesis (`isForall = false`) kernel existence of the closed `1,345`-fn Option-B V2
Kissat+ModeV+JIT x86-64 NX `RoCodeImage` (`<= std3`).** -/
theorem exists_lkSfV2KissatX64_roCodeImage_built :
    ∃ img : RoCodeImage,
      lkSfV2KissatX64Built img ∧
      img.roRelocs.length = 2 ∧
      (img.roEntry? "lk_sf_native_bin_table").isSome = true ∧
      (img.roEntry? "lk_sf_native_bin_count").isSome = true ∧
      (img.roEntry? "lk_sf_nb_trig_bv_solve").isSome = true ∧
      (img.roEntry? "lk_sf_v2_builtin_mv_bytes").isSome = true ∧
      (img.roEntry? "lk_sf_v2_builtin_mv_len_val").isSome = true :=
  ⟨lkSfV2KissatX64Img, lkSfV2KissatX64Img_built, lkSfV2KissatX64Img_roMeta⟩

end

#assert_std3 lkSfV2KissatX64Img
#assert_std3 lkSfV2KissatX64Img_built
#assert_std3 lkSfV2KissatX64Img_roMeta
#assert_std3 lkSfV2KissatX64Img_size_eq
#assert_std3 exists_lkSfV2KissatX64_roCodeImage_built

end LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
