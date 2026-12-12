/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Meta
import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Enc0
import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Enc1
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Meta
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Enc0
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Enc1

/-! # Pass-2 `Nat`-Literal Image Assembly for `bwenL0CardSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0Card

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_lit bwenL0CardSolverImg := bwenL0CardSolverMeta
  with [cardEnc0.rawNat, cardEnc1.rawNat, cardEnc2.rawNat,
        cardEnc3.rawNat, cardEnc4.rawNat, cardEnc5.rawNat]
  exports ["bwen_l0_card_solve_bytes", "bwen_l0_card_path_bytes"]

end LeanQbe.T.Amd64.Examples.NativeNumOptL0Card
