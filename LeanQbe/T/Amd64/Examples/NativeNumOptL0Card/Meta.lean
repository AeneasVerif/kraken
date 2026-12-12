/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeNumOpt.Sk0
import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.SkCard
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Sk0
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.SkCard

/-! # Global Image Metadata & Label Table for `bwenL0CardSolverImg` (`6` Shards, `2` Exports) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0Card

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_meta bwenL0CardSolverMeta :=
  [NativeNumOpt.sk0, NativeNumOpt.sk1, NativeNumOpt.sk2, skCard0, skCard1, skCard2]
  exports ["bwen_l0_card_solve_bytes", "bwen_l0_card_path_bytes"] (sortSlices := 6)

end LeanQbe.T.Amd64.Examples.NativeNumOptL0Card
