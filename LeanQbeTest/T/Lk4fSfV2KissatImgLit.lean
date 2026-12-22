/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
import LeanQbeTest.T.Lk4fSfV2KissatImgEnc0
import LeanQbeTest.T.Lk4fSfV2KissatImgEnc1
import LeanQbeTest.T.Lk4fSfV2KissatImgEnc2
import LeanQbeTest.T.Lk4fSfV2KissatImgEnc3
meta import Lean
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
meta import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
meta import LeanQbeTest.T.Lk4fSfV2KissatImgEnc0
meta import LeanQbeTest.T.Lk4fSfV2KissatImgEnc1
meta import LeanQbeTest.T.Lk4fSfV2KissatImgEnc2
meta import LeanQbeTest.T.Lk4fSfV2KissatImgEnc3
meta import LeanQbeTest.T.Common.AxiomAudit

/-! # Pass-2 Literal Assembly for `1,345`-Fn V2 Kissat `RoCodeImage` (`95` Shards) -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2KissatImgLit

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
open LeanQbeTest.T.Lk4fSfV2KissatImgMeta
open LeanQbeTest.T.Lk4fSfV2KissatImgEnc0
open LeanQbeTest.T.Lk4fSfV2KissatImgEnc1
open LeanQbeTest.T.Lk4fSfV2KissatImgEnc2
open LeanQbeTest.T.Lk4fSfV2KissatImgEnc3

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2KissatImgLit"

x64_ro_img_lit v2KissatLit := v2KissatMeta
  with
    [ encV2_0.rawNat, encV2_1.rawNat, encV2_2.rawNat, encV2_3.rawNat, encV2_4.rawNat
    , encV2_5.rawNat, encV2_6.rawNat, encV2_7.rawNat, encV2_8.rawNat, encV2_9.rawNat
    , encV2_10.rawNat, encV2_11.rawNat, encV2_12.rawNat, encV2_13.rawNat, encV2_14.rawNat
    , encV2_15.rawNat, encV2_16.rawNat, encV2_17.rawNat, encV2_18.rawNat, encV2_19.rawNat
    , encV2_20.rawNat, encV2_21.rawNat, encV2_22.rawNat, encV2_23.rawNat, encV2_24.rawNat
    , encV2_25.rawNat, encV2_26.rawNat, encV2_27.rawNat, encV2_28.rawNat, encV2_29.rawNat
    , encV2_30.rawNat, encV2_31.rawNat, encV2_32.rawNat, encV2_33.rawNat, encV2_34.rawNat
    , encV2_35.rawNat, encV2_36.rawNat, encV2_37.rawNat, encV2_38.rawNat, encV2_39.rawNat
    , encV2_40.rawNat, encV2_41.rawNat, encV2_42.rawNat, encV2_43.rawNat, encV2_44.rawNat
    , encV2_45.rawNat, encV2_46.rawNat, encV2_47.rawNat, encV2_48.rawNat, encV2_49.rawNat
    , encV2_50.rawNat, encV2_51.rawNat, encV2_52.rawNat, encV2_53.rawNat, encV2_54.rawNat
    , encV2_55.rawNat, encV2_56.rawNat, encV2_57.rawNat, encV2_58.rawNat, encV2_59.rawNat
    , encV2_60.rawNat, encV2_61.rawNat, encV2_62.rawNat, encV2_63.rawNat, encV2_64.rawNat
    , encV2_65.rawNat, encV2_66.rawNat, encV2_67.rawNat, encV2_68.rawNat, encV2_69.rawNat
    , encV2_70.rawNat, encV2_71.rawNat, encV2_72.rawNat, encV2_73.rawNat, encV2_74.rawNat
    , encV2_75.rawNat, encV2_76.rawNat, encV2_77.rawNat, encV2_78.rawNat, encV2_79.rawNat
    , encV2_80.rawNat, encV2_81.rawNat, encV2_82.rawNat, encV2_83.rawNat, encV2_84.rawNat
    , encV2_85.rawNat, encV2_86.rawNat, encV2_87.rawNat, encV2_88.rawNat, encV2_89.rawNat
    , encV2_90.rawNat, encV2_91.rawNat, encV2_92.rawNat, encV2_93.rawNat, encV2_94.rawNat ]
  exports v2KissatPack.allExports

end LeanQbeTest.T.Lk4fSfV2KissatImgLit
