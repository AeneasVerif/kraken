/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SgUpdateDeMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.FeMulWin4Math
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.CombAndScalarSMath

/-!
# Shared Bao1x BioCrypto Arithmetic Foundations (Aggregator)

Re-exports the four modular BioCrypto arithmetic foundation libraries:
- `SwarDivstepMath`: SWAR `0x6000`-biased 15+15 `divstep2`
  (`DIVSTEP2_SWAR`, `divsteps_swar_half`, `divsteps_n`)
- `SgUpdateDeMath`: `b30`-centered single-pass `sg_update_de` range invariant &
  mod-`p25519` congruence
- `FeMulWin4Math`: `fe_mul_win4` 4-bit window accumulation, carry bounds, and mod-`p25519` reduction
- `CombAndScalarSMath`: signed `2×6`/`2×4`-comb scalar decomposition &
  Phase B `scalar_s` Barrett reduction
-/
