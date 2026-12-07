/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Hdr
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalc.WnfTactics
public import LeanQbe.T.Logic.FrameCalcExt.SubExpr
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Logic.FrameCalcExt.ListSimp
public import LeanQbe.T.Logic.TailrecLoop
public import LeanQbe.T.Logic.ControlComb
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Logic.C0Switch
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.ListSimp
meta import LeanQbe.T.Logic.TailrecLoop
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.C0Switch

/-!
# Bitblast FrameCalc Proof Prelude (`Proofs.Lib.ProofPrelude`)

Single prelude import for `Bitblast/Proofs/*` activating `FrameCalc`, `Std.C0`, `C0Stepper`
(`fsteps`, `fsteps_nogrp`, `fcall`, `fcall!`), `WnfTactics` (`wnf`, `wnf_omega`),
`FrameCalcExt.{SubExpr, LoopTactic, ListSimp}` (`c0_subexpr!`, `fwhile`, `fjoin`, `fjoin0`,
`flist`), `TailrecLoop` (`floop`), `C0Grind` (`c0_grind`, `c0_bv_bit_grind`), `C0Switch`, and
scoped `@[framecalc]` unfolding rules for `bvHdrMem`, `bvBlastMem*`, `bvCoiMem*`, and `bvDimacsMem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Spec

/-- Scoped `@[framecalc]` bridge from `bvHdrMem h s` to `c0_record_bytes!` `Eq (s.At h)`. -/
@[scoped framecalc] public theorem bvHdrMem_fc_eq (h : BitVec 64) (s : BVHdrState) :
    bvHdrMem h s = Eq (s.At h) :=
  bvHdrMem_eq_BVHdrState_At h s

fc_unfold bvBlastMem
fc_unfold bvBlastMemAt
fc_unfold bvCoiMem
fc_unfold bvCoiMemAt
fc_unfold bvCoiMemDataAt
fc_unfold bvDimacsMem

export LeanQbe.T.FC (bv32_setWidth64_toNat)

/-- Right-shift by `1` on `BitVec 32` divides `.toNat` by `2`. -/
public theorem bv32_ushr1_eq_div2 (x : BitVec 32) :
    (x >>> 1).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Low-bit mask `(x &&& 1#32).toNat = x.toNat % 2`. -/
public theorem bv32_and1_toNat (x : BitVec 32) :
    (x &&& 1#32).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]

/-- `(x &&& 1#32).toNat ≤ 1`. -/
public theorem bv32_and1_le_one (x : BitVec 32) :
    (x &&& 1#32).toNat ≤ 1 := by
  rw [bv32_and1_toNat]; omega

end LeanQbe.T.Examples.Bitblast.Proofs.Lib
