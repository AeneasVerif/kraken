/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Meta
import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Enc
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Enc

/-! # Pass-2 `Nat`-Literal Image Assembly for `bwenL0CardSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0Card

open LeanQbe.T.Amd64.AsmV2.ImageCheck
x64_img_lit bwenL0CardSolverImg := bwenL0CardSolverMeta
  with [cardEnc0.rawNat, cardEnc1.rawNat, cardEnc2.rawNat,
        cardEnc3.rawNat, cardEnc4.rawNat, cardEnc5.rawNat]
  exports ["bwen_l0_card_solve_bytes", "bwen_l0_card_path_bytes",
           "bwen_l0_card_solve_arena", "bwen_l0_card_path_arena"]

end LeanQbe.T.Examples.NumOpt.Amd64.L0Card
