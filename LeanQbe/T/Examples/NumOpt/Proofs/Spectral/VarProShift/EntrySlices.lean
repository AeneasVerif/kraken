/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Src.Spectral.VarProShift
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# `NumOpt.Proofs.Spectral.VarProShift.EntrySlices`: `c0_subexpr_slice!` Entry Decomposition

Decomposes `bwen_varpro_shift_apply_bytes_body` into `8` compact, opaque-continuation slices
(`vpEntrySlice`, `vpS1Slice`, `vpS2Slice`, `vpS3Slice`, `vpS4Slice`, `vpS5Slice`, `vpS6Slice`,
`vpS7Slice`) + `vpS8Sub` so every stage proof runs in ~1–2 seconds with zero AST blowup.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.EntrySlices

open LeanQbe.T LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.NumOpt.Src.Spectral.VarProShift

public section

c0_subexpr! vpErrBuf from bwen_varpro_shift_apply_bytes_body at
  [to_group 1, body 0]

c0_subexpr! vpS1 from bwen_varpro_shift_apply_bytes_body at
  [to_group 1, entry,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]

c0_subexpr! vpErrProb1 from vpS1 at [to_group 1, body 0]

c0_subexpr! vpS2 from vpS1 at
  [to_group 1, entry,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]

c0_subexpr! vpErrProb2 from vpS2 at [to_group 1, body 0, to_group 1, body 0]

c0_subexpr! vpS3 from vpS2 at
  [to_group 1, body 0, to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF]

c0_subexpr! vpErrShf from vpS3 at [to_group 1, body 0]

c0_subexpr! vpS4 from vpS3 at
  [to_group 1, entry,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT]

c0_subexpr! vpErrProbX from vpS4 at
  [to_group 1, body 0, to_jnz 1, jnzT, to_jnz 1, jnzF]

c0_subexpr! vpS5 from vpS4 at [to_group 1, body 0, to_jnz 1, jnzF]

c0_subexpr! vpErrProbReg from vpS5 at
  [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0]

c0_subexpr! vpS6 from vpS5 at [to_group 1, body 0, to_jnz 1, jnzF]

c0_subexpr! vpErrProbG0 from vpS6 at
  [to_group 1, entry, to_jnz 1, jnzT, to_group 1, body 0]

c0_subexpr! vpErrProbG1 from vpS6 at
  [to_group 1, entry, to_jnz 1, jnzT, to_group 1, entry,
   to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0]

c0_subexpr! vpS7 from vpS6 at [to_group 1, body 0]

c0_subexpr! vpS8 from vpS7 at [to_group 1, body 0, to_jnz 1, jnzF]

c0_subexpr! vpErrNonfin from vpS8 at
  [after_call "bwen_shf_apply_vec", to_jnz 1, jnzF]

c0_subexpr! vpHdrEmit from vpS8 at
  [after_call "bwen_shf_apply_vec", to_jnz 1, jnzT]

c0_subexpr_slice! vpEntrySlice from bwen_varpro_shift_apply_bytes_body at [] cut
  [kErr at [to_group 1, body 0],
   kNext at [to_group 1, entry,
     to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
     to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
     to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]]

c0_subexpr_slice! vpS1Slice from vpS1 at [] cut
  [kErr at [to_group 1, body 0],
   kNext at [to_group 1, entry,
     to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
     to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]]

c0_subexpr_slice! vpS2Slice from vpS2 at [] cut
  [kErr at [to_group 1, body 0, to_group 1, body 0],
   kNext at [to_group 1, body 0, to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF]]

c0_subexpr_slice! vpS3Slice from vpS3 at [] cut
  [kErr at [to_group 1, body 0],
   kNext at [to_group 1, entry,
     to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
     to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT]]

c0_subexpr_slice! vpS4Slice from vpS4 at [] cut
  [kErr at [to_group 1, body 0, to_jnz 1, jnzT, to_jnz 1, jnzF],
   kNext at [to_group 1, body 0, to_jnz 1, jnzF]]

c0_subexpr_slice! vpS5Slice from vpS5 at [] cut
  [kErr at [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0],
   kNext at [to_group 1, body 0, to_jnz 1, jnzF]]

c0_subexpr_slice! vpS6Slice from vpS6 at [] cut
  [kErr0 at [to_group 1, entry, to_jnz 1, jnzT, to_group 1, body 0],
   kErr1 at [to_group 1, entry, to_jnz 1, jnzT, to_group 1, entry,
     to_jnz 1, jnzF, to_jnz 1, jnzF,
     to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0],
   kNext at [to_group 1, body 0]]

c0_subexpr_slice! vpS7Slice from vpS7 at [] cut
  [kNext at [to_group 1, body 0, to_jnz 1, jnzF]]

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.EntrySlices
