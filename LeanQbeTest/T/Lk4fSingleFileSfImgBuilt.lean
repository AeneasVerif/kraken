/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileX64Emit
import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
import LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
import LeanQbeTest.T.Lk4fSingleFileSfImgMeta
import LeanQbeTest.T.Lk4fSingleFileSfImgLit
import LeanQbeTest.T.Lk4fSingleFileSfImgChk0
import LeanQbeTest.T.Lk4fSingleFileSfImgChk1
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
meta import LeanQbeTest.T.Lk4fSingleFileSfImgMeta
meta import LeanQbeTest.T.Lk4fSingleFileSfImgLit
meta import LeanQbeTest.T.Lk4fSingleFileSfImgChk0
meta import LeanQbeTest.T.Lk4fSingleFileSfImgChk1
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Zero-Hypothesis Kernel Existence Proof of `Lk4fSingleFileX64Emit.lkSfX64Built`
(`Lk4fSingleFileSfImgBuilt`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `sorry`, `0` `native_decide`, `0`
`maxHeartbeats`, slim public closure: chains all `44` sharded `DirChunkOk` proofs into an exact
closed theorem `exists_lkSfX64Built : ∃ img : RoCodeImage, Lk4fSingleFileX64Emit.lkSfX64Built img`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileSfImgBuilt

open LeanQbe.T.Native
open LeanQbe.T.Amd64.Native
open LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileX64Emit
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
open LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
open LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
open LeanQbeTest.T.Lk4fSingleFileSfImgMeta
open LeanQbeTest.T.Lk4fSingleFileSfImgLit
open LeanQbeTest.T.Lk4fSingleFileSfImgChk0
open LeanQbeTest.T.Lk4fSingleFileSfImgChk1

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileSfImgBuilt"

x64_ro_chain_image_p sf899Img := lkSfX64AllCode
  from lkSfX64Chunks
  with
    [ chkSf0, chkSf1, chkSf2, chkSf3, chkSf4, chkSf5, chkSf6, chkSf7, chkSf8, chkSf9
    , chkSf10, chkSf11, chkSf12, chkSf13, chkSf14, chkSf15, chkSf16, chkSf17, chkSf18, chkSf19
    , chkSf20, chkSf21, chkSf22, chkSf23, chkSf24, chkSf25, chkSf26, chkSf27, chkSf28, chkSf29
    , chkSf30, chkSf31, chkSf32, chkSf33, chkSf34, chkSf35, chkSf36, chkSf37, chkSf38, chkSf39
    , chkSf40, chkSf41, chkSf42 ]
  ro chkSf43
  pack sf899Pack
  imgLit sf899Lit
  using sf899Meta
  (sorted := sf899Sorted)
  exports lkSfRoExports
  rodata []
  proof lkSfX64AllCode_eq_chunks_flatten
  (symsA := lkSfAllFnAddrSyms)
  (symsB := [])

/-- **Zero-hypothesis (`isForall = false`) kernel existence proof of
`Lk4fSingleFileX64Emit.lkSfX64Built` on the real `899`-fn SingleFile x86-64 `RoCodeImage`
(`<= std3`, `0` `sorry`, `0` `native_decide`)!** -/
public theorem exists_lkSfX64Built : ∃ img : RoCodeImage, lkSfX64Built img := by
  have hb := sf899Img.built6
  refine ⟨sf899Img.roImg, hb.1, ?_, hb.2.2.2.2.1⟩
  have h1 : sf899Img.roImg.rodataOff = sf899Pack.roStart := hb.2.2.2.2.2.2.1
  have h2 : sf899Img.roImg.text.size = sf899Lit.len := hb.2.2.2.2.2.2.2.1
  have h3 : sf899Pack.roStart = sf899Lit.len := rfl
  rw [h1, h2, h3]

#assert_std3 exists_lkSfX64Built

end LeanQbeTest.T.Lk4fSingleFileSfImgBuilt
