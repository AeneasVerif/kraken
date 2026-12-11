/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.Std.Index64
public import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalcExt.SubExpr
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Logic.FrameCalcExt.ListSimp
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPreludeSyntax
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
import LeanQbe.T.Logic.FrameCalcExt.StateLens

/-!
# Kissat FrameCalc V2 Proof Prelude (`Proofs.Lib.ProofPrelude`)

Single import for new/ported Kissat V2 and Vibesat proof files, activating `FrameCalc`, `Std.C0`,
`C0Stepper`, `FrameCalcExt.{SubExpr, LoopTactic, ListSimp}`, `C0Grind` (`c0_grind`,
`c0_bv_bit_grind`, `c0_bv_pack`), `Common.BitVec`, `ArrSetAuto` (`fcarve`, `sep_perm`), `SortKit`,
`wnf_omega`, `fc_fields`, `hdr_bounds` / `hdr_bounds_preserve` / `hdr_bounds_set!`,
`sort_kit_proj` / `sort_kit_heap!`, and 1-line `ArrSet` dischargers `arr_congr` and `arr_lens_sub`.

Recommended file header for new Kissat proof files:
```lean
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Common
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true
-- Keep framecalc.addr.boundedFirst = false (per docs/framecalc_guide.md §1.8)
```
-/

set_option autoImplicit false

/- Re-export `C0Grind` + `Common.BitVec` `[scoped grind]` pack under `LeanQbe.T.FC` so any module
importing `ProofPrelude` with `open scoped LeanQbe.T.FC` activates them automatically. -/
namespace LeanQbe.T.FC

attribute [scoped grind =]
  Nat.and_two_pow_sub_one_eq_mod
  LeanQbe.T.bv_toNat_and_two_pow_sub_one
  BitVec.toNat_ofNat BitVec.toNat_setWidth BitVec.truncate_eq_setWidth BitVec.setWidth_setWidth
  LeanQbe.T.Examples.Kissat.Proofs.Common.nat_xor1_div2
  LeanQbe.T.Examples.Kissat.Proofs.Common.nat_xor1_xor1
  LeanQbe.T.Examples.Kissat.Proofs.Common.nat_two_mul_xor_one
  LeanQbe.T.Examples.Kissat.Proofs.Common.nat_two_mul_add_one_xor_one
  LeanQbe.T.Examples.Kissat.Proofs.Common.idx_mul4_div4
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv32_setWidth64_toNat
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv32_xor1_toNat
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv32_xor1_div2
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv32_lshr1_toNat
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv32_shr1_toNat
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv64_shr1_toNat
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv8_sext32_eq0_iff_all
  LeanQbe.T.Examples.Kissat.Ref.litVar_litNeg
  LeanQbe.T.Examples.Kissat.Ref.litSign_litNeg
  LeanQbe.T.Examples.Kissat.Ref.litPol_litNeg
  LeanQbe.T.Examples.Kissat.Ref.litNeg_litNeg
  LeanQbe.T.Examples.Kissat.Proofs.Dense.arenaClauseLits_length
  LeanQbe.T.Examples.Kissat.Proofs.Dense.arenaClauseLits_getElem

attribute [scoped grind hom]
  LeanQbe.T.Examples.Kissat.Proofs.Dense.arenaClauseLits_length_eq

attribute [scoped grind .]
  LeanQbe.T.Examples.Kissat.Ref.litNeg_ne_self
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv32_and_lit_lt
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv32_and_cnt_lt
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv32_and_perm_lt

end LeanQbe.T.FC
