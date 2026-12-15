/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusLivePxbar1x9Cec
public import Bao1xOssBusNetlist.OssBusLivePxbar2x9Cec
public import Bao1xOssBusNetlist.OssBusLivePxbar2x15Cec

/-!
# Opt-In Live x86-64 JIT CEC Umbrella: Open-Source `pxbar` Crossbars (`OssBusLivePxbarCec`)

Aggregates the three split per-netlist live 5-image zero-gap x86-64 CEC certificates
(`imgs = 5`, `flat = 0`, ZERO open hypotheses, strictly `<= std3` + pinned `_native_obs`):
1. `OssBusLivePxbar1x9Cec`: `oss_pxbar_1x9_bio_gl.v` (`2,158` FF) ≡ `qOssPxbar1x9Bio`.
2. `OssBusLivePxbar2x9Cec`: `oss_pxbar_2x9_bio_gl.v` (`3,416` FF) ≡ `qOssPxbar2x9Bio`.
3. `OssBusLivePxbar2x15Cec`: `oss_pxbar_2x15_full_gl.v` (`4,892` FF) ≡ `qOssPxbar2x15Full`
   (`rc = 20` UNSAT + 1-bit flipped negative-control mutant `rc = 10` SAT).
-/
