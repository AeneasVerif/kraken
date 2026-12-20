/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
import LeanQbeTest.T.Lk4fSingleFileKissatImgEnc0
import LeanQbeTest.T.Lk4fSingleFileKissatImgEnc1
import LeanQbeTest.T.Lk4fSingleFileKissatImgEnc2
import LeanQbeTest.T.Lk4fSingleFileKissatImgEnc3
meta import Lean
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgEnc0
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgEnc1
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgEnc2
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgEnc3
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-2 Literal Assembly for `1,398`-Fn Kissat `RoCodeImage` (`99` Shards)
(`Lk4fSingleFileKissatImgLit`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatImgLit

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
open LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
open LeanQbeTest.T.Lk4fSingleFileKissatImgEnc0
open LeanQbeTest.T.Lk4fSingleFileKissatImgEnc1
open LeanQbeTest.T.Lk4fSingleFileKissatImgEnc2
open LeanQbeTest.T.Lk4fSingleFileKissatImgEnc3

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatImgLit"

x64_ro_img_lit kissatLit := kissatMeta
  with
    [ encK0.rawNat, encK1.rawNat, encK2.rawNat, encK3.rawNat, encK4.rawNat, encK5.rawNat
    , encK6.rawNat, encK7.rawNat, encK8.rawNat, encK9.rawNat, encK10.rawNat, encK11.rawNat
    , encK12.rawNat, encK13.rawNat, encK14.rawNat, encK15.rawNat, encK16.rawNat, encK17.rawNat
    , encK18.rawNat, encK19.rawNat, encK20.rawNat, encK21.rawNat, encK22.rawNat, encK23.rawNat
    , encK24.rawNat, encK25.rawNat, encK26.rawNat, encK27.rawNat, encK28.rawNat, encK29.rawNat
    , encK30.rawNat, encK31.rawNat, encK32.rawNat, encK33.rawNat, encK34.rawNat, encK35.rawNat
    , encK36.rawNat, encK37.rawNat, encK38.rawNat, encK39.rawNat, encK40.rawNat, encK41.rawNat
    , encK42.rawNat, encK43.rawNat, encK44.rawNat, encK45.rawNat, encK46.rawNat, encK47.rawNat
    , encK48.rawNat, encK49.rawNat, encK50.rawNat, encK51.rawNat, encK52.rawNat, encK53.rawNat
    , encK54.rawNat, encK55.rawNat, encK56.rawNat, encK57.rawNat, encK58.rawNat, encK59.rawNat
    , encK60.rawNat, encK61.rawNat, encK62.rawNat, encK63.rawNat, encK64.rawNat, encK65.rawNat
    , encK66.rawNat, encK67.rawNat, encK68.rawNat, encK69.rawNat, encK70.rawNat, encK71.rawNat
    , encK72.rawNat, encK73.rawNat, encK74.rawNat, encK75.rawNat, encK76.rawNat, encK77.rawNat
    , encK78.rawNat, encK79.rawNat, encK80.rawNat, encK81.rawNat, encK82.rawNat, encK83.rawNat
    , encK84.rawNat, encK85.rawNat, encK86.rawNat, encK87.rawNat, encK88.rawNat, encK89.rawNat
    , encK90.rawNat, encK91.rawNat, encK92.rawNat, encK93.rawNat, encK94.rawNat, encK95.rawNat
    , encK96.rawNat, encK97.rawNat, encK98.rawNat ]
  exports kissatPack.allExports

end LeanQbeTest.T.Lk4fSingleFileKissatImgLit
