/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbeTest.T.Lk4fSingleFileSfImgMeta
import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
import LeanQbeTest.T.Lk4fSingleFileSfImgEnc0
import LeanQbeTest.T.Lk4fSingleFileSfImgEnc1
meta import Lean
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
meta import LeanQbeTest.T.Lk4fSingleFileSfImgMeta
meta import LeanQbeTest.T.Lk4fSingleFileSfImgEnc0
meta import LeanQbeTest.T.Lk4fSingleFileSfImgEnc1
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-2 Literal Assembly for `899`-Fn SingleFile `RoCodeImage` (`Lk4fSingleFileSfImgLit`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileSfImgLit

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
open LeanQbeTest.T.Lk4fSingleFileSfImgMeta
open LeanQbeTest.T.Lk4fSingleFileSfImgEnc0
open LeanQbeTest.T.Lk4fSingleFileSfImgEnc1

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileSfImgLit"

x64_ro_img_lit sf899Lit := sf899Meta
  with
    [ encSf0.rawNat, encSf1.rawNat, encSf2.rawNat, encSf3.rawNat, encSf4.rawNat, encSf5.rawNat
    , encSf6.rawNat, encSf7.rawNat, encSf8.rawNat, encSf9.rawNat, encSf10.rawNat, encSf11.rawNat
    , encSf12.rawNat, encSf13.rawNat, encSf14.rawNat, encSf15.rawNat, encSf16.rawNat
    , encSf17.rawNat, encSf18.rawNat, encSf19.rawNat, encSf20.rawNat, encSf21.rawNat
    , encSf22.rawNat, encSf23.rawNat, encSf24.rawNat, encSf25.rawNat, encSf26.rawNat
    , encSf27.rawNat, encSf28.rawNat, encSf29.rawNat, encSf30.rawNat, encSf31.rawNat
    , encSf32.rawNat, encSf33.rawNat, encSf34.rawNat, encSf35.rawNat, encSf36.rawNat
    , encSf37.rawNat, encSf38.rawNat, encSf39.rawNat, encSf40.rawNat, encSf41.rawNat
    , encSf42.rawNat, encSf43.rawNat ]
  exports sf899Pack.allExports

end LeanQbeTest.T.Lk4fSingleFileSfImgLit
