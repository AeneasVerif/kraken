/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Sk
import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Sk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Sk
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Sk

/-! # Global Image Metadata & Label Table for `bwenL0CardSolverImg` (`6` Shards) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0Card

open LeanQbe.T.Amd64.AsmV2.ImageCheck
x64_img_meta bwenL0CardSolverMeta :=
  [Convex.sk0, Convex.sk1, Convex.sk2, skCard0, skCard1, skCard2]
  exports ["bwen_l0_card_solve_bytes", "bwen_l0_card_path_bytes",
           "bwen_l0_card_solve_arena", "bwen_l0_card_path_arena"] (sortSlices := 6)

end LeanQbe.T.Examples.NumOpt.Amd64.L0Card
